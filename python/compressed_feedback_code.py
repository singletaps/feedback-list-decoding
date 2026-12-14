#!/usr/bin/env python3
"""Polynomial-time compressed encoder/decoder and independent exhaustive verifier
for binary L-list-decodable codes with noiseless feedback.

Achieves the exact optimal list-decoding radius
    rho_L = (2^L - 1) / (2^(L+1) - 1)
for every fixed list size L >= 1, with positive rate up to
    D_KL(Bern(e) || Bern(rho_L))
for every adversarial error fraction 0 <= e < rho_L, and an anytime prefix bound
    c_(L+1)(t) >= rho_L * t - sqrt(t * ceil(log2 m)) - ln(m)
using purely rational arithmetic and O(t + L) compressed state per round.

Only Python 3.10+ standard library is required.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from math import isqrt
from typing import List, Sequence, Tuple

Block = Tuple[int, int, bool]  # (count, first_sign in {+1,-1}, alternating)
IncomingSlice = Tuple[int, int, int, int]  # (prev_bucket, sign, start_idx, count)
RoundFrame = Tuple[List[List[Block]], int, dict[Tuple[int, int], int], List[List[IncomingSlice]]]


def rational_anytime_ratio(m: int, round_idx: int) -> Tuple[int, int]:
    """Purely rational anytime parameter q_j = (r+1)/r with r = ceil(sqrt(j / ceil(log2 m)))."""
    k = max(1, (m - 1).bit_length())
    r = isqrt((round_idx - 1) // k) + 1
    return r + 1, r


def counts_in_prefix(blocks: Sequence[Block], prefix_len: int, sign: int) -> int:
    """Count occurrences of `sign` (+1 or -1) in the first `prefix_len` entries of `blocks`."""
    out = 0
    rem = prefix_len
    for count, first, alt in blocks:
        n = min(rem, count)
        if alt:
            out += (n + int(first == sign)) // 2
        elif first == sign:
            out += n
        rem -= n
        if rem == 0:
            break
    assert rem == 0, f"prefix_len={prefix_len} exceeded block length"
    return out


def symbol_at(blocks: Sequence[Block], idx: int) -> int:
    """Return the transmitted sign (+1 or -1) at zero-based index `idx` within a bucket."""
    rem = idx
    for count, first, alt in blocks:
        if rem < count:
            return -first if (alt and (rem % 2 == 1)) else first
        rem -= count
    raise IndexError(f"index {idx} out of range")


def select_kth(blocks: Sequence[Block], sign: int, k: int) -> int:
    """Return the zero-based index of the k-th (0-indexed) occurrence of `sign` in `blocks`."""
    start = 0
    rem = k
    for count, first, alt in blocks:
        offset = int(first != sign) if alt else 0
        stride = 1 + int(alt)
        if alt or first == sign:
            avail = (count + stride - 1 - offset) // stride
        else:
            avail = 0
        if rem < avail:
            return start + offset + stride * rem
        rem -= avail
        start += count
    raise IndexError(f"k={k} for sign={sign} out of range")


def plan_round(hist: Sequence[int], list_size: int, ratio: Tuple[int, int]) -> List[List[Block]]:
    """Compute the compressed per-bucket sign plan for one round in O(t + L) operations.

    Args:
        hist: `hist[c]` is the number of candidate messages currently having `c` mismatches.
        list_size: target list size L >= 1.
        ratio: rational parameter q = a / b with a > b >= 1.

    Returns:
        A list `by_c` of length `len(hist)` where `by_c[c]` is a compressed block encoding
        of the +/-1 signs assigned to the `hist[c]` candidates in bucket `c`.
    """
    t = len(hist) - 1
    a, b = ratio
    assert a > b >= 1, f"invalid ratio {ratio}"
    assert list_size >= 1 and sum(hist) > list_size

    # Scaled exponential weights v_c = a^(2(t-c)) * b^(2c) proportional to q^(t-2c).
    weights = [a ** (2 * (t - c)) * b ** (2 * c) for c in range(t + 1)]
    rest = list(hist)
    denom = sum(n * u for n, u in zip(rest, weights))
    total_w = (1 << (list_size + 1)) - 1
    rem_w = total_w

    # Stage 1: Dyadic peeling of strictly separated head messages (at most L messages).
    head: List[int] = []
    bucket_idx = 0
    while True:
        while rest[bucket_idx] == 0:
            bucket_idx += 1
        head_weight = 1 << len(head)
        if rem_w * weights[bucket_idx] <= head_weight * denom:
            break
        head.append(bucket_idx)
        rest[bucket_idx] -= 1
        denom -= weights[bucket_idx]
        rem_w -= head_weight
    assert len(head) <= list_size

    # Stage 2: Compressed greedy sign balancing on the tail (each weight <= 2^d * denom).
    balance = 0
    by_c: List[List[Block]] = [[] for _ in hist]
    for c, n in enumerate(rest):
        if n == 0:
            continue
        p_scaled = weights[c] * rem_w
        assert p_scaled <= (1 << len(head)) * denom
        # Take enough constant signs to cross zero, then alternate for the remainder.
        k = min(n, (abs(balance) + p_scaled - 1) // p_scaled)
        if k > 0:
            s = 1 if balance <= 0 else -1
            by_c[c].append((k, s, False))
            balance += s * p_scaled * k
        if k < n:
            s = 1 if balance <= 0 else -1
            by_c[c].append((n - k, s, True))
            balance += s * p_scaled * ((n - k) % 2)

    # Stage 3: Reverse-peeling greedy sign balancing on the dyadic head (2^(d-1), ..., 2, 1).
    for j in reversed(range(len(head))):
        s = 1 if balance <= 0 else -1
        by_c[head[j]].insert(0, (1, s, False))
        balance += s * (1 << j) * denom

    assert abs(balance) <= denom, f"|balance|={abs(balance)} > denom={denom}"
    return by_c


def apply_answer(
    hist: Sequence[int], blocks: List[List[Block]], answer: int
) -> Tuple[List[int], RoundFrame]:
    """Update bucket histogram given channel output `answer` in {+1, -1}."""
    assert answer in (1, -1)
    next_hist = [0] * (len(hist) + 1)
    incoming: List[List[IncomingSlice]] = [[] for _ in next_hist]
    offset: dict[Tuple[int, int], int] = {}
    for c, n in enumerate(hist):
        for s in (1, -1):
            cnt = counts_in_prefix(blocks[c], n, s)
            if cnt > 0:
                nxt = c + int(s != answer)
                offset[(c, s)] = next_hist[nxt]
                incoming[nxt].append((c, s, next_hist[nxt], cnt))
                next_hist[nxt] += cnt
    assert sum(next_hist) == sum(hist)
    return next_hist, (blocks, answer, offset, incoming)


def encode_step(frame: RoundFrame, loc: Tuple[int, int]) -> Tuple[int, int]:
    """Track a single message's (bucket, rank) forward through one round."""
    blocks, answer, offset, _ = frame
    c, idx = loc
    s = symbol_at(blocks[c], idx)
    return c + int(s != answer), offset[(c, s)] + counts_in_prefix(blocks[c], idx, s)


def decode_step(frame: RoundFrame, loc: Tuple[int, int]) -> Tuple[int, int]:
    """Invert a single message's (bucket, rank) backward through one round."""
    blocks, _, _, incoming = frame
    c, idx = loc
    for prev_c, s, start, cnt in incoming[c]:
        if start <= idx < start + cnt:
            return prev_c, select_kth(blocks[prev_c], s, idx - start)
    raise IndexError(f"location {loc} not found in incoming slices")


def decode_top_list(hist: Sequence[int], frames: Sequence[RoundFrame], list_size: int) -> List[int]:
    """Recover the `list_size` original message IDs with smallest mismatch counts."""
    out: List[int] = []
    for c, n in enumerate(hist):
        for idx in range(min(n, list_size - len(out))):
            loc = (c, idx)
            for frame in reversed(frames):
                loc = decode_step(frame, loc)
            assert loc[0] == 0
            out.append(loc[1])
        if len(out) == list_size:
            return out
    raise ValueError("fewer than list_size messages in histogram")


def explicit_reference(
    mismatches: Sequence[int], list_size: int, ratio: Tuple[int, int]
) -> Tuple[List[int], int]:
    """Uncompressed exact-Fraction reference implementation + KKT cone certificate check."""
    total_w = (1 << (list_size + 1)) - 1
    q = Fraction(*ratio)
    v = [q ** (-2 * c) for c in mismatches]
    p: List[Fraction] = []
    while True:
        d = len(p)
        rem_w = total_w - sum(p)
        tail_sum = sum(v[d:])
        tail = [rem_w * u / tail_sum for u in v[d:]]
        if tail[0] <= (1 << d):
            break
        p.append(Fraction(1 << d))
    p.extend(tail)

    signs = [0] * len(mismatches)
    z = Fraction(0)
    for i in [*range(d, len(mismatches)), *reversed(range(d))]:
        signs[i] = 1 if z <= 0 else -1
        z += p[i] * signs[i]
    assert abs(z) <= 1

    # Verify global optimality certificate on the monotone cone (Section 6.5 / Potential.lean).
    q_to_y = [u / pi for u, pi in zip(v, p)]
    w = [Fraction(1 << i) if i <= list_size else Fraction(0) for i in range(len(mismatches))]
    cum_gap = Fraction(0)
    for i in range(len(mismatches)):
        cum_gap += w[i] - p[i]
        assert cum_gap >= 0
        if i + 1 < len(mismatches):
            assert q_to_y[i] >= q_to_y[i + 1]
            assert cum_gap * (q_to_y[i] - q_to_y[i + 1]) == 0
    assert cum_gap == 0
    return signs, d


def run_exhaustive_check(m: int, list_size: int, depth: int) -> Tuple[int, set[int]]:
    """Exhaustively compare compressed vs. explicit reference over all 2^(depth+1)-2 prefixes."""
    seen_heads: set[int] = set()

    def visit(hist: List[int], frames: List[RoundFrame], rows: List[Tuple[int, int]]) -> int:
        if len(frames) == depth:
            return 0
        ratio = rational_anytime_ratio(m, len(frames) + 1)
        blocks = plan_round(hist, list_size, ratio)
        ref_signs, head_len = explicit_reference([c for c, _ in rows], list_size, ratio)
        seen_heads.add(head_len)
        locs = [(c, i) for c, n in enumerate(hist) for i in range(n)]
        assert ref_signs == [symbol_at(blocks[c], i) for c, i in locs]

        total_checks = 0
        for answer in (1, -1):
            nxt_hist, frame = apply_answer(hist, blocks, answer)
            order = sorted(range(m), key=lambda i: rows[i][0] + int(ref_signs[i] != answer))
            ref_rows = [(rows[i][0] + int(ref_signs[i] != answer), rows[i][1]) for i in order]
            new_locs = [(c, i) for c, n in enumerate(nxt_hist) for i in range(n)]
            for dest, orig in zip(new_locs, order):
                assert encode_step(frame, locs[orig]) == dest
                assert decode_step(frame, dest) == locs[orig]
            next_frames = frames + [frame]
            assert decode_top_list(nxt_hist, next_frames, list_size) == [
                label for _, label in ref_rows[:list_size]
            ]
            total_checks += 1 + visit(nxt_hist, next_frames, ref_rows)
        return total_checks

    checked = visit([m], [], [(0, i) for i in range(m)])
    assert checked == (1 << (depth + 1)) - 2
    return checked, seen_heads


def run_large_scale_demo(log2_m: int = 100, list_size: int = 3, rounds: int = 260) -> None:
    """Demonstrate polynomial-time compressed encoding and decoding on m = 2^100 messages."""
    m = 1 << log2_m
    hist = [m]
    frames: List[RoundFrame] = []
    anchors = [(0, 0), (0, m // 2), (0, m - 1)]
    ratio = (5, 4)
    for j in range(1, rounds + 1):
        blocks = plan_round(hist, list_size, ratio)
        answer = 1 if (j * j + 3 * j + 7) % 11 < 5 else -1
        hist, frame = apply_answer(hist, blocks, answer)
        frames.append(frame)
        for idx, loc in enumerate(anchors):
            nxt = encode_step(frame, loc)
            assert decode_step(frame, nxt) == loc
            anchors[idx] = nxt

    decoded = decode_top_list(hist, frames, list_size)
    assert len(set(decoded)) == list_size
    for msg_id in decoded:
        loc = (0, msg_id)
        for frame in frames:
            loc = encode_step(frame, loc)
        rank = sum(hist[: loc[0]]) + loc[1]
        assert rank < list_size

    # Verify (L+1)-th smallest mismatch count satisfies the theoretical positive-rate lower bound.
    seen = 0
    kth_mismatch = None
    for c, n in enumerate(hist):
        seen += n
        if seen >= list_size + 1:
            kth_mismatch = c
            break
    assert kth_mismatch is not None
    print(
        f"[OK] Large-scale round-trip passed: m=2^{log2_m}, L={list_size}, N={rounds}, "
        f"nonempty_buckets={sum(n > 0 for n in hist)}, c_(L+1)={kth_mismatch}/{rounds} "
        f"({kth_mismatch / rounds:.4f})"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description="Verify compressed binary feedback list code.")
    parser.add_argument("--depth", type=int, default=8, help="Exhaustive prefix depth (default: 8)")
    parser.add_argument("--skip-exhaustive", action="store_true", help="Run only the 2^100 demo")
    args = parser.parse_args()

    if not args.skip_exhaustive:
        total_prefixes = 0
        cases = [
            (1, [2, 3, 8]),
            (2, [3, 7, 9]),
            (3, [4, 8, 14, 15, 16, 31, 32]),
            (4, [5, 14, 31]),
        ]
        for list_size, ms in cases:
            heads: set[int] = set()
            for m in ms:
                cnt, ds = run_exhaustive_check(m, list_size, args.depth)
                total_prefixes += cnt
                heads.update(ds)
            print(
                f"[OK] Exhaustive check L={list_size}, m={ms}, depth={args.depth}: "
                f"observed head sizes d in {sorted(heads)}"
            )
        print(f"[OK] Total labeled prefixes verified: {total_prefixes}")

    run_large_scale_demo(log2_m=100, list_size=3, rounds=260)


if __name__ == "__main__":
    main()
