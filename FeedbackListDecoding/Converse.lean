module

public import FeedbackListDecoding.Defs

/-!
# Matching Converse (Upper Bound) via an Explicit Virtual Adversary

This file formalizes the self-contained inductive adversary matching
`ρ_L = (2^L - 1) / (2^(L+1) - 1)` for every fixed list size `L ≥ 1` and
every message count `m ≥ 2^(L+1) - 1`.

We build the adversary as an explicit stateful virtual responder
(`VirtualAdvState`) that takes any query `q : Fin m → Bool` and returns
a virtual answer `b' : Bool`. This serves two purposes:
1. Feeding `q = strat ys` directly proves the exact adversarial upper bound
   `adversarial_converse` (`c_(L+1)(N) ≤ ⌈ρ_L N⌉`) and `list_decoder_converse`.
2. Flipping `b'` independently with probability `z` proves the exact matching
   converse for the `BSC(p)` zero-rate list-decoding error exponent in
   `RandomNoise.lean`.
-/

@[expose] public section

namespace FeedbackListDecoding

/-- Internal state of the deterministic virtual worst-case adversary on a
fixed target set `S0` of size `2^(L+1) - 1`. -/
structure VirtualAdvState (m : ℕ) where
  /-- Current active subset of size `2^(ell+1) - 1`. -/
  active : Finset (Fin m)
  /-- Current inductive level `ell ≤ L`. -/
  ell : ℕ
  /-- Messages already unconditionally guaranteed to finish `≤ theta`. -/
  saved : Finset (Fin m)
  /-- Virtual mismatch counts accumulated under virtual answers only. -/
  counts : Fin m → ℕ

/-- Canonical tie-breaking total order by `(counts, index)`. -/
def countLe {m : ℕ} (counts : Fin m → ℕ) (i j : Fin m) : Prop :=
  counts i < counts j ∨ (counts i = counts j ∧ i.val ≤ j.val)

instance {m : ℕ} (counts : Fin m → ℕ) : DecidableRel (countLe counts) := by
  intro i j; unfold countLe; infer_instance

instance {m : ℕ} (counts : Fin m → ℕ) : IsTrans (Fin m) (countLe counts) := ⟨by
  intro a b c hab hbc
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hbc with h3 | ⟨h3, h4⟩
  · left; exact lt_trans h1 h3
  · left; omega
  · left; omega
  · right; exact ⟨h1.trans h3, le_trans h2 h4⟩⟩

instance {m : ℕ} (counts : Fin m → ℕ) : Std.Antisymm (countLe counts) := ⟨by
  intro a b hab hba
  rcases hab with h1 | ⟨h1, h2⟩ <;> rcases hba with h3 | ⟨h3, h4⟩
  · omega
  · omega
  · omega
  · exact Fin.ext (le_antisymm h2 h4)⟩

instance {m : ℕ} (counts : Fin m → ℕ) : Std.Total (countLe counts) := ⟨by
  intro a b
  rcases lt_trichotomy (counts a) (counts b) with h | h | h
  · left; left; exact h
  · rcases le_total a.val b.val with h1 | h2
    · left; right; exact ⟨h, h1⟩
    · right; right; exact ⟨h.symm, h2⟩
  · right; left; exact h⟩

/-- Pick the `k` elements of `S` with smallest `counts` (tie-broken by index). -/
def smallestSubset {m : ℕ} (counts : Fin m → ℕ) (S : Finset (Fin m)) (k : ℕ) : Finset (Fin m) :=
  ((S.sort (countLe counts)).take k).toFinset

lemma smallestSubset_subset {m : ℕ} (counts : Fin m → ℕ) (S : Finset (Fin m)) (k : ℕ) :
    smallestSubset counts S k ⊆ S := by
  intro i hi
  unfold smallestSubset at hi
  rw [List.mem_toFinset] at hi
  have hmem : i ∈ S.sort (countLe counts) := List.mem_of_mem_take hi
  exact (Finset.mem_sort _).1 hmem

lemma card_smallestSubset {m : ℕ} (counts : Fin m → ℕ) (S : Finset (Fin m)) {k : ℕ}
    (hk : k ≤ S.card) :
    (smallestSubset counts S k).card = k := by
  unfold smallestSubset
  have hnd : ((S.sort (countLe counts)).take k).Nodup := (Finset.sort_nodup _ _).take
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left hk

/-- Every element of `smallestSubset counts S k` has count `≤` every element of
`S \ smallestSubset counts S k`. -/
lemma smallestSubset_le_compl {m : ℕ} (counts : Fin m → ℕ) (S : Finset (Fin m)) (k : ℕ)
    {i j : Fin m} (hi : i ∈ smallestSubset counts S k)
    (hj : j ∈ S \ smallestSubset counts S k) :
    counts i ≤ counts j := by
  unfold smallestSubset at hi hj
  set l := S.sort (countLe counts)
  have hsorted : l.Pairwise (countLe counts) := Finset.pairwise_sort _ _
  rw [List.mem_toFinset, List.mem_iff_getElem] at hi
  rcases hi with ⟨a, ha, haeq⟩
  have ha_lt_k : a < k := by rw [List.length_take] at ha; exact (Nat.lt_min.1 ha).1
  have ha_lt_l : a < l.length := by rw [List.length_take] at ha; exact (Nat.lt_min.1 ha).2
  have hi_eq : l[a]'ha_lt_l = i := by simpa [List.getElem_take] using haeq
  rw [Finset.mem_sdiff, List.mem_toFinset] at hj
  have hj_mem : j ∈ l := (Finset.mem_sort _).2 hj.1
  rcases List.mem_iff_getElem.1 hj_mem with ⟨b, hb_lt_l, hbeq⟩
  have hb_ge_k : k ≤ b := by
    by_contra hlt
    push Not at hlt
    apply hj.2
    rw [List.mem_iff_getElem]
    refine ⟨b, ?_, ?_⟩
    · rw [List.length_take]; exact Nat.lt_min.2 ⟨hlt, hb_lt_l⟩
    · rw [List.getElem_take]; exact hbeq
  have hab : a < b := lt_of_lt_of_le ha_lt_k hb_ge_k
  have hrel := (List.pairwise_iff_getElem.1 hsorted) a b ha_lt_l hb_lt_l hab
  rw [hi_eq, hbeq] at hrel
  rcases hrel with h | ⟨h, _⟩
  · exact Nat.le_of_lt h
  · exact le_of_eq h

/-- Taking the smallest `r` elements out of a set `S` of size `2*r` has sum at
most half the total sum. -/
lemma two_mul_sum_smallestSubset_le {m : ℕ} (counts : Fin m → ℕ)
    (S : Finset (Fin m)) {r : ℕ} (hcard : S.card = 2 * r) :
    2 * ∑ i ∈ smallestSubset counts S r, (counts i : ℤ) ≤ ∑ i ∈ S, (counts i : ℤ) := by
  set T := smallestSubset counts S r
  have hTsub : T ⊆ S := smallestSubset_subset counts S r
  have hTcard : T.card = r := card_smallestSubset counts S (by omega)
  have hCcard : (S \ T).card = r := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.2 hTsub, hcard, hTcard]; omega
  have hsplit : ∑ i ∈ S, (counts i : ℤ) =
      (∑ i ∈ T, (counts i : ℤ)) + ∑ j ∈ S \ T, (counts j : ℤ) := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hTsub]
  rw [hsplit]
  have hle : ∑ i ∈ T, (counts i : ℤ) ≤ ∑ j ∈ S \ T, (counts j : ℤ) := by
    by_cases hr : r = 0
    · have hTe : T = ∅ := Finset.card_eq_zero.1 (by omega)
      have hCe : S \ T = ∅ := Finset.card_eq_zero.1 (by omega)
      rw [hCe, hTe]
    · have hTne : T.Nonempty := Finset.card_pos.1 (by omega)
      set M := T.sup' hTne counts
      have hTle : ∑ i ∈ T, (counts i : ℤ) ≤ (r : ℤ) * (M : ℤ) := by
        calc
          ∑ i ∈ T, (counts i : ℤ) ≤ ∑ _i ∈ T, (M : ℤ) := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact_mod_cast Finset.le_sup' counts hi
          _ = (T.card : ℤ) * (M : ℤ) := by simp
          _ = (r : ℤ) * (M : ℤ) := by rw [hTcard]
      have hMle : (r : ℤ) * (M : ℤ) ≤ ∑ j ∈ S \ T, (counts j : ℤ) := by
        rcases Finset.exists_mem_eq_sup' hTne counts with ⟨i₀, hi₀, hMeq⟩
        calc
          (r : ℤ) * (M : ℤ) = ((S \ T).card : ℤ) * (M : ℤ) := by rw [hCcard]
          _ = ∑ _j ∈ S \ T, (M : ℤ) := by simp
          _ ≤ ∑ j ∈ S \ T, (counts j : ℤ) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hMval : M = counts i₀ := hMeq
            rw [hMval]
            exact_mod_cast smallestSubset_le_compl counts S r hi₀ hj
      exact le_trans hTle hMle
  linarith

/-- One reduction step: if `ell > 0` and some `i₀ ∈ active` attains `counts i₀ = theta - h`,
move `i₀` to `saved`, replace `active` by the `2^ell - 1` smallest elements of
`active.erase i₀`, and decrement `ell`. -/
def reduceOnce {m : ℕ} (theta : ℤ) (h : ℕ) (st : VirtualAdvState m) : VirtualAdvState m :=
  match st.ell with
  | 0 => st
  | ell' + 1 =>
    let hits := st.active.filter fun i => (st.counts i : ℤ) = theta - (h : ℤ)
    if hne : hits.Nonempty then
      let i₀ := hits.min' hne
      let rest := st.active.erase i₀
      { active := smallestSubset st.counts rest (2 ^ (ell' + 1) - 1)
        ell := ell'
        saved := insert i₀ st.saved
        counts := st.counts }
    else st

/-- Iterate `reduceOnce` up to `fuel` times (sufficient with `fuel = st.ell`). -/
def reduceState {m : ℕ} (theta : ℤ) (h : ℕ) : ℕ → VirtualAdvState m → VirtualAdvState m
  | 0, st => st
  | fuel + 1, st => reduceState theta h fuel (reduceOnce theta h st)

/-- Invariant maintained by `VirtualAdvState` with `h` rounds remaining. -/
structure VirtualAdvInv {m : ℕ} (S0 : Finset (Fin m)) (L : ℕ) (theta : ℤ) (h : ℕ)
    (st : VirtualAdvState m) : Prop where
  active_sub : st.active ⊆ S0
  saved_sub : st.saved ⊆ S0
  disj : Disjoint st.active st.saved
  level_eq : st.saved.card + st.ell = L
  active_card : st.active.card = 2 ^ (st.ell + 1) - 1
  saved_bound : ∀ i ∈ st.saved, (st.counts i : ℤ) + (h : ℤ) ≤ theta
  min_bound : st.ell ≠ 0 → ∀ i ∈ st.active, theta - (h : ℤ) ≤ (st.counts i : ℤ)
  sum_bound :
    ∑ i ∈ st.active, (st.counts i : ℤ) ≤
      (2 ^ (st.ell + 1) - 1 : ℤ) * theta - (2 ^ st.ell - 1 : ℤ) * (h : ℤ)

lemma reduceOnce_inv {m : ℕ} {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ} {h : ℕ}
    {st : VirtualAdvState m} (hinv : VirtualAdvInv S0 L theta h st) :
    VirtualAdvInv S0 L theta h (reduceOnce theta h st) := by
  unfold reduceOnce
  cases hell : st.ell with
  | zero => simpa [hell] using hinv
  | succ ell' =>
    dsimp only
    set hits := st.active.filter fun i => (st.counts i : ℤ) = theta - (h : ℤ)
    split_ifs with hne
    · set i₀ := hits.min' hne
      have hi₀_mem : i₀ ∈ hits := Finset.min'_mem hits hne
      have hi₀_act : i₀ ∈ st.active := (Finset.mem_filter.1 hi₀_mem).1
      have hi₀_eq : (st.counts i₀ : ℤ) = theta - (h : ℤ) := (Finset.mem_filter.1 hi₀_mem).2
      set rest := st.active.erase i₀
      set r := 2 ^ (ell' + 1) - 1
      have hr_pos : 1 ≤ 2 ^ (ell' + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hrest_card : rest.card = 2 * r := by
        have hact := hinv.active_card
        rw [hell] at hact
        rw [Finset.card_erase_of_mem hi₀_act, hact]
        have hpow : 2 ^ (ell' + 1 + 1) = 2 * 2 ^ (ell' + 1) := by rw [pow_succ']
        omega
      set T := smallestSubset st.counts rest r
      have hTsub_rest : T ⊆ rest := smallestSubset_subset st.counts rest r
      have hTsub_act : T ⊆ st.active :=
          Finset.Subset.trans hTsub_rest (Finset.erase_subset i₀ st.active)
      have hi₀_not_T : i₀ ∉ T := fun hmem => (Finset.notMem_erase i₀ st.active) (hTsub_rest hmem)
      have hi₀_not_saved : i₀ ∉ st.saved :=
        Finset.disjoint_left.1 hinv.disj hi₀_act
      have hne0 : st.ell ≠ 0 := by omega
      refine
        { active_sub := Finset.Subset.trans hTsub_act hinv.active_sub
          saved_sub := Finset.insert_subset (hinv.active_sub hi₀_act) hinv.saved_sub
          disj := by
            rw [Finset.disjoint_insert_right]
            exact ⟨hi₀_not_T, Finset.disjoint_of_subset_left hTsub_act hinv.disj⟩
          level_eq := by
            dsimp only
            rw [Finset.card_insert_of_notMem hi₀_not_saved]
            have := hinv.level_eq
            omega
          active_card := card_smallestSubset st.counts rest (by omega)
          saved_bound := by
            intro i hi
            dsimp only at hi ⊢
            rw [Finset.mem_insert] at hi
            rcases hi with rfl | hi
            · linarith
            · exact hinv.saved_bound i hi
          min_bound := fun _ i hi => hinv.min_bound hne0 i (hTsub_act hi)
          sum_bound := ?_ }
      dsimp only
      have hhalf : 2 * ∑ i ∈ T, (st.counts i : ℤ) ≤ ∑ i ∈ rest, (st.counts i : ℤ) :=
        two_mul_sum_smallestSubset_le st.counts rest hrest_card
      have hsum_rest :
          ∑ i ∈ rest, (st.counts i : ℤ) =
            (∑ i ∈ st.active, (st.counts i : ℤ)) - (st.counts i₀ : ℤ) := by
        rw [Finset.sum_erase_eq_sub hi₀_act]
      have hsum_act := hinv.sum_bound
      rw [hell] at hsum_act
      have hpow1 : ((2 : ℤ) ^ (ell' + 1 + 1)) = 2 * (2 : ℤ) ^ (ell' + 1) := by
        rw [pow_succ']
      have hpow2 : ((2 : ℤ) ^ (ell' + 1)) = 2 * (2 : ℤ) ^ ell' := by
        rw [pow_succ']
      rw [hpow1, hpow2] at hsum_act
      change ∑ i ∈ T, (st.counts i : ℤ) ≤
        ((2 : ℤ) ^ (ell' + 1) - 1) * theta - ((2 : ℤ) ^ ell' - 1) * (h : ℤ)
      rw [hpow2]
      linarith
    · simpa [hell] using hinv

lemma reduceState_inv {m : ℕ} {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ} {h : ℕ}
    (fuel : ℕ) {st : VirtualAdvState m} (hinv : VirtualAdvInv S0 L theta h st) :
    VirtualAdvInv S0 L theta h (reduceState theta h fuel st) := by
  induction fuel generalizing st with
  | zero => exact hinv
  | succ fuel ih => exact ih (reduceOnce_inv hinv)

lemma reduceOnce_counts {m : ℕ} (theta : ℤ) (h : ℕ) (st : VirtualAdvState m) :
    (reduceOnce theta h st).counts = st.counts := by
  unfold reduceOnce
  cases st.ell with
  | zero => rfl
  | succ _ =>
    dsimp only
    split_ifs <;> rfl

lemma reduceState_counts {m : ℕ} (theta : ℤ) (h : ℕ) (fuel : ℕ) (st : VirtualAdvState m) :
    (reduceState theta h fuel st).counts = st.counts := by
  induction fuel generalizing st with
  | zero => rfl
  | succ fuel ih =>
    rw [reduceState, ih, reduceOnce_counts]

lemma reduceOnce_ell_or_strict {m : ℕ} (theta : ℤ) (h : ℕ) (st : VirtualAdvState m) :
    (reduceOnce theta h st).ell = 0 ∨
    (∀ i ∈ (reduceOnce theta h st).active, (st.counts i : ℤ) ≠ theta - (h : ℤ)) ∨
    (reduceOnce theta h st).ell < st.ell := by
  unfold reduceOnce
  cases hell : st.ell with
  | zero => left; exact hell
  | succ ell' =>
    dsimp only
    split_ifs with hne
    · right; right; dsimp only; omega
    · right; left
      intro i hi heq
      apply hne
      exact ⟨i, Finset.mem_filter.2 ⟨hi, heq⟩⟩

lemma reduceState_ready {m : ℕ} (theta : ℤ) (h : ℕ) :
    ∀ (fuel : ℕ) (st : VirtualAdvState m), st.ell ≤ fuel →
      (reduceState theta h fuel st).ell = 0 ∨
      ∀ i ∈ (reduceState theta h fuel st).active,
        ((reduceState theta h fuel st).counts i : ℤ) ≠ theta - (h : ℤ) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hle
    left
    have : st.ell = 0 := Nat.eq_zero_of_le_zero hle
    simpa [reduceState] using this
  | succ fuel ih =>
    intro st hle
    rw [reduceState]
    rcases reduceOnce_ell_or_strict theta h st with h0 | hstrict | hlt
    · exact ih (reduceOnce theta h st) (by omega)
    · have hfix : ∀ k (s : VirtualAdvState m),
          (∀ i ∈ s.active, (s.counts i : ℤ) ≠ theta - (h : ℤ)) →
          reduceState theta h k s = s := by
        intro k
        induction k with
        | zero => intro s _; rfl
        | succ k ihk =>
          intro s hs
          have h1 : reduceOnce theta h s = s := by
            unfold reduceOnce
            cases hs_ell : s.ell with
            | zero => rfl
            | succ e' =>
              dsimp only
              split_ifs with hne
              · exfalso
                rcases hne with ⟨i, hi⟩
                exact hs i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2
              · rfl
          rw [reduceState, h1]
          exact ihk s hs
      have hstrict' : ∀ i ∈ (reduceOnce theta h st).active,
          ((reduceOnce theta h st).counts i : ℤ) ≠ theta - (h : ℤ) := by
        simpa [reduceOnce_counts] using hstrict
      rw [hfix fuel (reduceOnce theta h st) hstrict']
      right; exact hstrict'
    · exact ih (reduceOnce theta h st) (by omega)

/-- Choose one virtual response bit `b' : Bool` and update virtual state given
remaining horizon `h ≥ 1` and query `q : Fin m → Bool`. -/
def virtualAdvStep {m : ℕ} (theta : ℤ) (h : ℕ) (st : VirtualAdvState m)
    (q : Fin m → Bool) : Bool × VirtualAdvState m :=
  let st1 := reduceState theta h st.ell st
  let b' : Bool :=
    let nTrue := (st1.active.filter fun i => q i = true).card
    let nFalse := (st1.active.filter fun i => q i = false).card
    decide (nFalse ≤ nTrue)
  let st2 : VirtualAdvState m :=
    { active := st1.active
      ell := st1.ell
      saved := st1.saved
      counts := fun i => st1.counts i + if q i ≠ b' then 1 else 0 }
  (b', st2)

lemma virtualAdvStep_counts {m : ℕ} (theta : ℤ) (h : ℕ) (st : VirtualAdvState m)
    (q : Fin m → Bool) (i : Fin m) :
    (virtualAdvStep theta h st q).2.counts i =
      st.counts i + if q i ≠ (virtualAdvStep theta h st q).1 then 1 else 0 := by
  unfold virtualAdvStep
  dsimp only
  rw [reduceState_counts]

/-- One step of `virtualAdvStep` preserves `VirtualAdvInv` from `h + 1` to `h`. -/
lemma virtualAdvStep_inv {m : ℕ} {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ} {h : ℕ}
    {st : VirtualAdvState m} (hinv : VirtualAdvInv S0 L theta (h + 1) st)
    (q : Fin m → Bool) :
    VirtualAdvInv S0 L theta h (virtualAdvStep theta (h + 1) st q).2 := by
  unfold virtualAdvStep
  dsimp only
  set st1 := reduceState theta (h + 1) st.ell st
  have hinv1 : VirtualAdvInv S0 L theta (h + 1) st1 := reduceState_inv st.ell hinv
  have hready := reduceState_ready theta (h + 1) st.ell st le_rfl
  set nTrue := (st1.active.filter fun i => q i = true).card
  set nFalse := (st1.active.filter fun i => q i = false).card
  set b' : Bool := decide (nFalse ≤ nTrue)
  have hpart : nTrue + nFalse = st1.active.card := by
    have hdisj : Disjoint
        (st1.active.filter fun i => q i = true)
        (st1.active.filter fun i => q i = false) := by
      rw [Finset.disjoint_filter]
      intro i _ h1 h2; rw [h1] at h2; cases h2
    have hunion :
        (st1.active.filter fun i => q i = true) ∪
        (st1.active.filter fun i => q i = false) = st1.active := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter]
      cases q i <;> simp
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hmis_card :
      (st1.active.filter fun i => q i ≠ b').card ≤ 2 ^ st1.ell - 1 := by
    have hact := hinv1.active_card
    have hpow : 2 ^ (st1.ell + 1) - 1 = 2 * (2 ^ st1.ell - 1) + 1 := by
      have : 1 ≤ 2 ^ st1.ell := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ']; omega
    by_cases hle : nFalse ≤ nTrue
    · have hb' : b' = true := by simp [b', hle]
      have hfil : (st1.active.filter fun i => q i ≠ b') =
          (st1.active.filter fun i => q i = false) := by
        ext i; simp [hb']
      rw [hfil]
      change nFalse ≤ 2 ^ st1.ell - 1
      omega
    · have hb' : b' = false := by simp [b', hle]
      have hfil : (st1.active.filter fun i => q i ≠ b') =
          (st1.active.filter fun i => q i = true) := by
        ext i; simp [hb']
      rw [hfil]
      change nTrue ≤ 2 ^ st1.ell - 1
      omega
  refine
    { active_sub := hinv1.active_sub
      saved_sub := hinv1.saved_sub
      disj := hinv1.disj
      level_eq := hinv1.level_eq
      active_card := hinv1.active_card
      saved_bound := by
        intro i hi
        dsimp only at hi ⊢
        have h1 := hinv1.saved_bound i hi
        have hinc : (if q i ≠ b' then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
        push_cast at h1 ⊢
        linarith
      min_bound := by
        intro hne0 i hi
        dsimp only at hne0 hi ⊢
        rcases hready with h0 | hstrict
        · exact absurd h0 hne0
        · have hmin1 : theta - ((h + 1 : ℕ) : ℤ) ≤ (st1.counts i : ℤ) := hinv1.min_bound hne0 i hi
          have hne : (st1.counts i : ℤ) ≠ theta - ((h + 1 : ℕ) : ℤ) := hstrict i hi
          have hinc : (0 : ℤ) ≤ if q i ≠ b' then 1 else 0 := by split_ifs <;> norm_num
          push_cast at hmin1 hne ⊢
          omega
      sum_bound := by
        dsimp only
        have hsum1 := hinv1.sum_bound
        have hstep :
            ∑ i ∈ st1.active, ((st1.counts i + if q i ≠ b' then 1 else 0 : ℕ) : ℤ) =
              (∑ i ∈ st1.active, (st1.counts i : ℤ)) +
              ((st1.active.filter fun i => q i ≠ b').card : ℤ) := by
          simp only [Nat.cast_add, Finset.sum_add_distrib, Finset.card_filter, Nat.cast_sum]
        rw [hstep]
        have hmc : ((st1.active.filter fun i => q i ≠ b').card : ℤ) ≤ (2 ^ st1.ell - 1 : ℤ) := by
          have h1 : 1 ≤ 2 ^ st1.ell := Nat.one_le_pow _ _ (by norm_num)
          exact_mod_cast hmis_card
        push_cast at hsum1 ⊢
        linarith }

/-- Initial state of the virtual adversary at `t = 0`, `h = N`. -/
def initVirtualAdv {m : ℕ} (S0 : Finset (Fin m)) (L : ℕ) : VirtualAdvState m :=
  { active := S0
    ell := L
    saved := ∅
    counts := fun _ => 0 }

/-- `initVirtualAdv` satisfies `VirtualAdvInv` for `theta = ⌈ρ_L * N⌉`. -/
lemma initVirtualAdv_inv {m : ℕ} {S0 : Finset (Fin m)} {L N : ℕ}
    (hS0 : S0.card = 2 ^ (L + 1) - 1) :
    VirtualAdvInv S0 L ⌈optRadius L * (N : ℝ)⌉ N (initVirtualAdv S0 L) := by
  set theta : ℤ := ⌈optRadius L * (N : ℝ)⌉
  refine
    { active_sub := Finset.Subset.rfl
      saved_sub := Finset.empty_subset S0
      disj := Finset.disjoint_empty_right S0
      level_eq := by simp [initVirtualAdv]
      active_card := hS0
      saved_bound := by intro i hi; simp [initVirtualAdv] at hi
      min_bound := by
        intro _ i _
        simp only [initVirtualAdv, Nat.cast_zero]
        have hle : theta ≤ (N : ℤ) := by
          rw [Int.ceil_le]
          have hrad : optRadius L ≤ 1 := le_of_lt (lt_trans (optRadius_lt_half L) (by norm_num))
          have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
          have : optRadius L * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hrad hN0
          simpa using this
        linarith
      sum_bound := by
        simp only [initVirtualAdv, Nat.cast_zero, Finset.sum_const_zero]
        have hceil : optRadius L * (N : ℝ) ≤ (theta : ℝ) := Int.le_ceil _
        have hWpos : (0 : ℝ) < (2 : ℝ) ^ (L + 1) - 1 := by
          have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (L + 1) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos L)
          linarith
        have hmul : ((2 : ℝ) ^ L - 1) * (N : ℝ) ≤ ((2 : ℝ) ^ (L + 1) - 1) * (theta : ℝ) := by
          unfold optRadius at hceil
          have h := mul_le_mul_of_nonneg_left hceil (le_of_lt hWpos)
          have hne : (2 : ℝ) ^ (L + 1) - 1 ≠ 0 := ne_of_gt hWpos
          field_simp [hne] at h
          linarith
        have hcast : ((2 ^ L - 1 : ℤ) * (N : ℤ) : ℝ) ≤
            ((2 ^ (L + 1) - 1 : ℤ) * theta : ℝ) := by
          push_cast; exact hmul
        have hint : (2 ^ L - 1 : ℤ) * (N : ℤ) ≤ (2 ^ (L + 1) - 1 : ℤ) * theta := by
          exact_mod_cast hcast
        linarith }

lemma succ_le_two_pow_succ_sub_one (k : ℕ) : k + 1 ≤ 2 ^ (k + 1) - 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hpow : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
    omega

/-- At horizon `h = 0`, at least `L + 1` messages in `S0` have final virtual
mismatch count `≤ theta`. -/
lemma virtualAdvInv_final_card {m : ℕ} {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ}
    {st : VirtualAdvState m} (hinv : VirtualAdvInv S0 L theta 0 st) :
    L + 1 ≤ (S0.filter fun i => (st.counts i : ℤ) ≤ theta).card := by
  have hact_le : ∀ i ∈ st.active, (st.counts i : ℤ) ≤ theta := by
    by_cases h0 : st.ell = 0
    · intro i hi
      have hcard1 : st.active.card = 1 := by rw [hinv.active_card, h0]; norm_num
      rcases Finset.card_eq_one.1 hcard1 with ⟨a, ha⟩
      have hia : i = a := by simpa [ha] using hi
      subst hia
      have hsum := hinv.sum_bound
      rw [ha, h0] at hsum
      simpa using hsum
    · intro i hi
      by_contra hgt
      push Not at hgt
      have hmin : ∀ j ∈ st.active, theta ≤ (st.counts j : ℤ) := by
        intro j hj
        simpa using hinv.min_bound h0 j hj
      have hsum_gt : (st.active.card : ℤ) * theta < ∑ j ∈ st.active, (st.counts j : ℤ) := by
        have hconst : (st.active.card : ℤ) * theta = ∑ _j ∈ st.active, theta := by simp
        rw [hconst]
        exact Finset.sum_lt_sum hmin ⟨i, hi, hgt⟩
      have hsum_le := hinv.sum_bound
      have hcard_cast : (st.active.card : ℤ) = (2 ^ (st.ell + 1) - 1 : ℤ) := by
        rw [hinv.active_card]
        have h1 : 1 ≤ 2 ^ (st.ell + 1) := Nat.one_le_pow _ _ (by norm_num)
        rw [Nat.cast_sub h1]; push_cast; rfl
      rw [hcard_cast] at hsum_gt
      simp only [Nat.cast_zero, mul_zero, sub_zero] at hsum_le
      linarith
  have hsub : st.active ∪ st.saved ⊆ S0.filter fun i => (st.counts i : ℤ) ≤ theta := by
    intro i hi
    rw [Finset.mem_filter]
    rw [Finset.mem_union] at hi
    rcases hi with hact | hsav
    · exact ⟨hinv.active_sub hact, hact_le i hact⟩
    · refine ⟨hinv.saved_sub hsav, ?_⟩
      simpa using hinv.saved_bound i hsav
  have hcard_union : (st.active ∪ st.saved).card = st.active.card + st.saved.card :=
    Finset.card_union_of_disjoint hinv.disj
  have hle := Finset.card_le_card hsub
  have h1 := succ_le_two_pow_succ_sub_one st.ell
  have h2 := hinv.active_card
  have h3 := hinv.level_eq
  omega

/-- Run the deterministic virtual adversary directly against `strat` for `h` rounds. -/
def runVirtualAdvOnStrat {m : ℕ} (strat : FeedbackStrategy m) (theta : ℤ) :
    (h : ℕ) → List Bool → VirtualAdvState m → List Bool × VirtualAdvState m
  | 0, ys, st => (ys, st)
  | h + 1, ys, st =>
    let res := virtualAdvStep theta (h + 1) st (strat ys)
    runVirtualAdvOnStrat strat theta h (ys ++ [res.1]) res.2

lemma runVirtualAdvOnStrat_spec {m : ℕ} (strat : FeedbackStrategy m)
    {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ} :
    ∀ (h : ℕ) (ys : List Bool) (st : VirtualAdvState m),
      VirtualAdvInv S0 L theta h st →
      (∀ i, st.counts i = mismatchCount strat ys i) →
      let out := runVirtualAdvOnStrat strat theta h ys st
      out.1.length = ys.length + h ∧
      VirtualAdvInv S0 L theta 0 out.2 ∧
      ∀ i, out.2.counts i = mismatchCount strat out.1 i
  | 0, ys, st, hinv, hcnt => by
    simp [runVirtualAdvOnStrat, hinv, hcnt]
  | h + 1, ys, st, hinv, hcnt => by
    simp only [runVirtualAdvOnStrat]
    set res := virtualAdvStep theta (h + 1) st (strat ys)
    have hinv' : VirtualAdvInv S0 L theta h res.2 := virtualAdvStep_inv hinv (strat ys)
    have hcnt' : ∀ i, res.2.counts i = mismatchCount strat (ys ++ [res.1]) i := by
      intro i
      rw [mismatchCount_append_singleton, ← hcnt i]
      exact virtualAdvStep_counts theta (h + 1) st (strat ys) i
    have ih := runVirtualAdvOnStrat_spec strat h (ys ++ [res.1]) res.2 hinv' hcnt'
    refine ⟨?_, ih.2.1, ih.2.2⟩
    have hlen := ih.1
    simp only [List.length_append, List.length_singleton] at hlen
    omega

/-- **Theorem (Matching Adversarial Converse for all `L ≥ 1`).**
For every list size `L ≥ 1`, every message set of size `m ≥ 2^(L+1) - 1`, every
horizon `N`, and every deterministic feedback strategy `strat`, there exists a
received transcript `ys` of length `N` for which at least `L + 1` messages have
mismatch count at most `⌈ρ_L * N⌉`. -/
theorem adversarial_converse {L m N : ℕ} (hm : totalWeight L ≤ m)
    (strat : FeedbackStrategy m) :
    ∃ ys : List Bool, ys.length = N ∧
      L + 1 ≤ (Finset.univ.filter fun i : Fin m =>
        (mismatchCount strat ys i : ℤ) ≤ ⌈optRadius L * (N : ℝ)⌉).card := by
  have hcard_univ : 2 ^ (L + 1) - 1 ≤ (Finset.univ : Finset (Fin m)).card := by
    simpa [totalWeight] using hm
  rcases Finset.exists_subset_card_eq hcard_univ with ⟨S0, _, hS0⟩
  set theta : ℤ := ⌈optRadius L * (N : ℝ)⌉
  have hinit := initVirtualAdv_inv (N := N) hS0
  have hspec := runVirtualAdvOnStrat_spec strat N [] (initVirtualAdv S0 L) hinit (fun i => by
    simp [initVirtualAdv])
  set out := runVirtualAdvOnStrat strat theta N [] (initVirtualAdv S0 L)
  refine ⟨out.1, ?_, ?_⟩
  · simpa using hspec.1
  · have hfin := virtualAdvInv_final_card hspec.2.1
    have hsub : (S0.filter fun i => (out.2.counts i : ℤ) ≤ theta) ⊆
        (Finset.univ.filter fun i : Fin m => (mismatchCount strat out.1 i : ℤ) ≤ theta) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨Finset.mem_univ i, ?_⟩
      simpa [hspec.2.2 i] using hi.2
    exact le_trans hfin (Finset.card_le_card hsub)

/-- **Corollary (List-Decoder Converse for all `L ≥ 1`).**
No deterministic binary feedback strategy and `L`-list decoder on `m ≥ 2^(L+1) - 1`
messages can tolerate `⌈ρ_L * N⌉` adversarial bit flips. -/
theorem list_decoder_converse {L m N : ℕ} (hm : totalWeight L ≤ m)
    (strat : FeedbackStrategy m) (dec : ListDecoder m)
    (hdec : ∀ ys, ys.length = N → (dec ys).card ≤ L) :
    ∃ (ys : List Bool) (i : Fin m),
      ys.length = N ∧
      (mismatchCount strat ys i : ℤ) ≤ ⌈optRadius L * (N : ℝ)⌉ ∧
      i ∉ dec ys := by
  rcases adversarial_converse hm strat with ⟨ys, hlen, hcard⟩
  set good := Finset.univ.filter fun i : Fin m =>
    (mismatchCount strat ys i : ℤ) ≤ ⌈optRadius L * (N : ℝ)⌉
  have hnot_sub : ¬ good ⊆ dec ys := by
    intro hsub
    have := Finset.card_le_card hsub
    have := hdec ys hlen
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨i, hi_good, hi_not_dec⟩
  exact ⟨ys, i, hlen, (Finset.mem_filter.1 hi_good).2, hi_not_dec⟩

end FeedbackListDecoding
