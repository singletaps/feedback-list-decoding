# Exact List-Decoding Radius and Zero-Rate Error Exponent for Binary Codes with Noiseless Feedback

[![Verify Lean 4 Proofs & Python Code](https://github.com/singletaps/feedback-list-decoding/actions/workflows/ci.yml/badge.svg)](https://github.com/singletaps/feedback-list-decoding/actions/workflows/ci.yml)

Machine-checked **Lean 4** formalization (zero `sorry`, standard axioms only), concise mathematical paper, and polynomial-time compressed encoder/decoder resolving the open problem of **Gupta and Zhang (ITCS 2025, [`arXiv:2410.01951`](https://arxiv.org/abs/2410.01951))** for all fixed list sizes $L \ge 1$.

---

## Main Results

Let $L \ge 1$ be any fixed list size, $W_L = 2^{L+1} - 1$, and
$$\rho_L = \frac{2^L - 1}{2^{L+1} - 1} = \frac{1}{2} - \frac{1}{2^{L+2} - 2}.$$

| List size $L$ | Optimal asymptotic radius $\rho_L$ | Status prior to this note |
|---:|---:|---|
| $1$ | $1/3$ | Berlekamp (1964) |
| $2$ | $3/7$ | Gupta & Zhang (ITCS 2025) |
| $3$ | $7/15$ | **Open in ITCS 2025** (Spencer–Winkler barrier $31/67$) |
| $4$ | $15/31$ | **Open in ITCS 2025** |
| General $L \ge 1$ | $\dfrac{2^L - 1}{2^{L+1} - 1}$ | **Resolved here for all $L \ge 1$** |

All three main theorems below are formally verified in Lean 4:

1. **Positive-Rate Adversarial $L$-List Decoding (`positive_rate_list_decoding`)**:
   For every fixed $L \ge 1$, every error fraction $0 \le e < \rho_L$, and every rate
   $$0 < R < D_{\mathrm{KL}}\!\bigl(\mathrm{Bern}(e)\,\|\,\mathrm{Bern}(\rho_L)\bigr),$$
   an explicit deterministic peeling-and-greedy feedback protocol with the minimum-mismatch $L$-list decoder recovers every true message suffering at most $eN$ adversarial bit flips for all $N \ge 1$ and $m \ge L+1$ with $\ln m \le RN$.
   Combined with the matching converse (`adversarial_converse` / `list_decoder_converse`, valid for all $m \ge 2^{L+1}-1$), this determines the exact $L$-list-decoding radius $\rho_L$ for all $L \ge 1$.

2. **Anytime Prefix Guarantee (`anytime_prefix_bound`)**:
   For every $L \ge 1$ and $m \ge L+1$, a single horizon-independent deterministic strategy guarantees on every received transcript of every length $t \ge 1$ that at most $L$ messages have mismatch count strictly below $\rho_L t - \sqrt{t \ln m}$.

3. **Exact Zero-Rate $\mathrm{BSC}(p)$ List-Decoding Error Exponent (`bsc_list_decoding_achievability` & `bsc_list_decoding_converse`)**:
   For every fixed $L \ge 1$ and $p \in (0, 1/2)$, the optimal zero-rate $L$-list-decoding error exponent over $\mathrm{BSC}(p)$ with noiseless feedback equals
   $$E_{f,L}(0, p) = -\ln\!\left(p^{\rho_L}(1-p)^{1-\rho_L} + p^{1-\rho_L}(1-p)^{\rho_L}\right),$$
   achieved **universally** (without knowing $p$) by the same potential strategy. For $L=1$ ($\rho_1 = 1/3$), this recovers the classical Berlekamp (1964) / Zigangirov (1976) zero-rate feedback reliability function $-\ln(p^{1/3}(1-p)^{2/3} + p^{2/3}(1-p)^{1/3})$.

---

## Core Proof Idea (30-Second Summary)

Classical sorted-alternating strategies (Spencer–Winkler) get stuck at $31/67 < 7/15$ when $L=3$. Instead, center the discrepancy state as $x_i(t) = t - 2c_i(t)$ and consider the **non-convex** dyadically weighted order-statistic potential
$$F(y) = \sum_{j=0}^{L} 2^j y_{[j]}, \qquad G_\beta(x) = \inf_{y \in \mathbb{R}^m}\!\left(F(y) + W_L \beta \ln\!\left(\frac{1}{m}\sum_{i=1}^m e^{(x_i - y_i)/\beta}\right)\right).$$
Because the weights $1, 2, 4, \dots, 2^L$ strictly *increase* on *decreasing* order statistics, no non-trivial tie block can exist inside the top $L+1$ coordinates at the global minimizer. An explicit peeling procedure constructs weights $p_i > 0$ ($\sum p_i = W_L$) whose head coordinates have exact power-of-two weights $1, 2, \dots, 2^{d-1}$ ($d \le L$) and whose tail coordinates all satisfy $p_i \le 2^d$, together with an algebraic KKT certificate proving global optimality of $y^*_i = x_i - \beta \ln p_i$ (using only rearrangement + Jensen for $\exp$ + summation by parts). Two-stage greedy sign balancing (tail first in $[-2^d, 2^d]$, then reverse dyadic head halving to $[-1, 1]$) guarantees $|\sum_i p_i s_i| \le 1$ at every step, yielding the exact one-step bound
$$G_\beta(x + b s) - G_\beta(x) \le W_L \beta \ln\!\left(\cosh(1/\beta) + \frac{b\delta}{W_L}\sinh(1/\beta)\right), \qquad |\delta| \le 1.$$

---

## Repository Layout

| Path | Description |
|---|---|
| [`FeedbackListDecoding/Defs.lean`](FeedbackListDecoding/Defs.lean) | Elementary definitions of the binary noiseless-feedback channel, `mismatchCount`, `optRadius`, `klBern`, `bscExponent`, and `minMismatchListDecoder`. **Start here to audit statement fidelity.** |
| [`FeedbackListDecoding/Converse.lean`](FeedbackListDecoding/Converse.lean) | Explicit stateful virtual worst-case adversary proving `adversarial_converse` and `list_decoder_converse` for all $L \ge 1$ and $m \ge 2^{L+1}-1$. |
| [`FeedbackListDecoding/GreedyBalance.lean`](FeedbackListDecoding/GreedyBalance.lean) | Constructive two-stage dyadic greedy sign balancing (`abs_sum_greedySignsSorted_le_one`). |
| [`FeedbackListDecoding/Potential.lean`](FeedbackListDecoding/Potential.lean) | Non-convex order-statistic potential $F$, $\log$-$\sum$-$\exp$ infimal convolution $G_\beta$, explicit peeling algorithm, global minimizer certificate (`peelMinimizerSorted_spec`), and exact/quadratic one-step bounds (`smoothPot_step_exact`, `smoothPot_step_quad`). |
| [`FeedbackListDecoding/Achievability.lean`](FeedbackListDecoding/Achievability.lean) | Fixed-$\alpha$ positive-rate theorem (`positive_rate_list_decoding`) and horizon-independent anytime prefix bound (`anytime_prefix_bound`). |
| [`FeedbackListDecoding/RandomNoise.lean`](FeedbackListDecoding/RandomNoise.lean) | Exact zero-rate $\mathrm{BSC}(p)$ list-decoding achievability (`bsc_list_decoding_achievability`) and virtual-adversary martingale + Gibbs converse (`bsc_list_decoding_converse`). |
| [`FeedbackListDecoding/Main.lean`](FeedbackListDecoding/Main.lean) | Top-level summary exports and `#print axioms` audit on every main theorem. |
| [`python/compressed_feedback_code.py`](python/compressed_feedback_code.py) | Standalone Python 3.10+ polynomial-time $O(t+L)$-bucket compressed encoder/decoder, exhaustive exact-Fraction verifier (8,160 prefixes), and $m = 2^{100}$ round-trip test. |
| [`paper/main.tex`](paper/main.tex) | Self-contained 4-page LaTeX note with full human-readable proofs. |

---

## Reproducing the Lean 4 Proof and Python Verification

### Lean 4 Verification

Requires `elan` / Lean 4 (toolchain pinned in `lean-toolchain` to `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0`):

```bash
lake exe cache get FeedbackListDecoding
lake build
```

To verify that all main theorems use zero `sorry` and only standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake env lean FeedbackListDecoding/Main.lean
```

### Python Compressed Encoder/Decoder Verification

Only Python 3.10+ standard library is needed:

```bash
python3 python/compressed_feedback_code.py
```

This verifies exact bit-for-bit agreement against an uncompressed `fractions.Fraction` reference implementation and KKT cone certificate across all 8,160 labeled prefixes of depth 1–8 for $(L, m)$ spanning $L \in \{1, 2, 3, 4\}$, plus a compressed round-trip test at $m = 2^{100}$, $L = 3$, $N = 260$.

---

## Scope, AI Disclosure, and Priority Note

* **Scope**: For fixed $L \ge 1$, this determines the exact asymptotic $L$-list-decoding radius $\rho_L$ (requiring $m \ge 2^{L+1}-1$ for the matching upper bound) and an explicit achievable positive rate $D_{\mathrm{KL}}(\mathrm{Bern}(e)\|\mathrm{Bern}(\rho_L))$ for $0 \le e < \rho_L$, as well as the exact zero-rate $\mathrm{BSC}(p)$ list-decoding error exponent. It does not determine the exact optimal radius for small $L+1 \le m < 2^{L+1}-1$ or the optimal positive-rate tradeoff curve $R_L(e)$ across $e \in (0, \rho_L)$.
* **AI Collaboration Disclosure**: Problem selection, oversight, verification, and publication are by a human researcher (`singletaps`). Proof discovery, extensions (compressed encoder/decoder and $\mathrm{BSC}(p)$ error exponent), Lean 4 formalization, and code verification were carried out collaboratively with AI reasoning assistants (Gemini and GPT/Codex). Every mathematical claim is independently checked by the Lean 4 kernel without `sorry`.
* **Literature Check**: Searches of arXiv, ITCS 2025, FOCS 2026, and the original authors' publication lists as of December 2026 did not locate a prior resolution of Gupta & Zhang's $L \ge 3$ open problem, though no automated search can guarantee global priority against unindexed drafts.
