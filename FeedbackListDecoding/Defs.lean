module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Binary Codes with Noiseless Feedback: Core Definitions

The encoder reads the received prefix. The decoder returns a set of message labels.
See [Gupta and Zhang](https://arxiv.org/abs/2410.01951) for the binary feedback model.

The radius and random-noise bounds of `G3` use nats. The adversarial capacity in
`G4L-CAPACITY` uses bits, with `log2` defined in `CapacityConverse`.
-/

@[expose] public section

namespace FeedbackListDecoding

/-- A deterministic binary encoding protocol with noiseless feedback for `m`
messages. Given the chronological list `h` of previously received channel bits,
`strat h i` is the next transmitted bit when the true message is `i`. -/
abbrev FeedbackStrategy (m : ℕ) := List Bool → Fin m → Bool

/-- A deterministic list decoder mapping a received channel transcript to a
subset of candidate messages. -/
abbrev ListDecoder (m : ℕ) := List Bool → Finset (Fin m)

/-- Map channel bits `{false, true}` to `{-1, +1} ⊂ ℝ`. -/
def signVal (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma signVal_true : signVal true = 1 := rfl
@[simp] lemma signVal_false : signVal false = -1 := rfl

lemma signVal_sq (b : Bool) : signVal b ^ 2 = 1 := by
  cases b <;> norm_num [signVal]

lemma abs_signVal (b : Bool) : |signVal b| = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_mul_self (b : Bool) : signVal b * signVal b = 1 := by
  cases b <;> norm_num [signVal]

lemma signVal_mul_eq (a b : Bool) :
    signVal a * signVal b = if a = b then 1 else -1 := by
  cases a <;> cases b <;> norm_num [signVal]

/-- Dyadic total weight `W_L = 2^(L+1) - 1`. -/
def totalWeight (L : ℕ) : ℕ := 2 ^ (L + 1) - 1

/-- Dyadic half-weight `r_L = 2^L - 1`. -/
def halfWeight (L : ℕ) : ℕ := 2 ^ L - 1

/-- Exact asymptotic L-list-decoding radius `ρ_L = (2^L - 1) / (2^(L+1) - 1)`. -/
noncomputable def optRadius (L : ℕ) : ℝ :=
  ((2 ^ L : ℝ) - 1) / ((2 ^ (L + 1) : ℝ) - 1)

/-- Binary Kullback–Leibler divergence `D_KL(Bern(e) ‖ Bern(ρ))` in nats. -/
noncomputable def klBern (e ρ : ℝ) : ℝ :=
  e * Real.log (e / ρ) + (1 - e) * Real.log ((1 - e) / (1 - ρ))

/-- Zero-rate `BSC(p)` L-list-decoding error exponent with noiseless feedback,
generalizing Berlekamp (1964) / Zigangirov (1976) (`L = 1`, `ρ₁ = 1/3`). -/
noncomputable def bscExponent (L : ℕ) (p : ℝ) : ℝ :=
  -Real.log (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
    p ^ (1 - optRadius L) * (1 - p) ^ optRadius L)

lemma totalWeight_pos (L : ℕ) : 0 < totalWeight L := by
  unfold totalWeight
  have h : 1 < 2 ^ (L + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos L)
    omega
  omega

lemma totalWeight_cast (L : ℕ) :
    (totalWeight L : ℝ) = (2 : ℝ) ^ (L + 1) - 1 := by
  unfold totalWeight
  have h1 : 1 ≤ 2 ^ (L + 1) := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_sub h1]
  push_cast
  rfl

lemma halfWeight_cast (L : ℕ) :
    (halfWeight L : ℝ) = (2 : ℝ) ^ L - 1 := by
  unfold halfWeight
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by norm_num)
  rw [Nat.cast_sub h1]
  push_cast
  rfl

lemma totalWeight_eq_two_mul_halfWeight_add_one (L : ℕ) :
    totalWeight L = 2 * halfWeight L + 1 := by
  unfold totalWeight halfWeight
  have h1 : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_succ']
  omega

lemma optRadius_eq_half_sub (L : ℕ) :
    optRadius L = ((totalWeight L : ℝ) - 1) / (2 * (totalWeight L : ℝ)) := by
  unfold optRadius
  rw [totalWeight_cast]
  have hW : (2 : ℝ) ^ (L + 1) - 1 ≠ 0 := by
    have h2 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos L)
    linarith
  field_simp [hW]
  ring

lemma one_sub_optRadius (L : ℕ) :
    1 - optRadius L = ((totalWeight L : ℝ) + 1) / (2 * (totalWeight L : ℝ)) := by
  rw [optRadius_eq_half_sub]
  have hW : (totalWeight L : ℝ) ≠ 0 := by
    exact_mod_cast (totalWeight_pos L).ne'
  field_simp [hW]
  ring

lemma optRadius_pos {L : ℕ} (hL : 1 ≤ L) : 0 < optRadius L := by
  unfold optRadius
  have hnum : (0 : ℝ) < (2 : ℝ) ^ L - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ L := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) hL
    linarith
  have hden : (0 : ℝ) < (2 : ℝ) ^ (L + 1) - 1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (L + 1) := by
      exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos L)
    linarith
  exact div_pos hnum hden

lemma optRadius_lt_half (L : ℕ) : optRadius L < 1 / 2 := by
  rw [optRadius_eq_half_sub]
  have hW : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
  linarith

/-- Number of mismatches between message `i`'s adaptive transmissions under
`strat` and the chronological received transcript `ys`. -/
def mismatchCount {m : ℕ} (strat : FeedbackStrategy m) (ys : List Bool) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun t : Fin ys.length =>
    strat (ys.take t.val) i ≠ ys[t]).card

@[simp] lemma mismatchCount_nil {m : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    mismatchCount strat [] i = 0 := by
  simp [mismatchCount]

lemma mismatchCount_append_singleton {m : ℕ} (strat : FeedbackStrategy m)
    (ys : List Bool) (b : Bool) (i : Fin m) :
    mismatchCount strat (ys ++ [b]) i =
      mismatchCount strat ys i + if strat ys i ≠ b then 1 else 0 := by
  unfold mismatchCount
  have hlen : (ys ++ [b]).length = ys.length + 1 := by simp
  let e : Fin (ys ++ [b]).length ≃ Fin (ys.length + 1) := finCongr hlen
  have hcard :
      (Finset.univ.filter fun t : Fin (ys ++ [b]).length =>
        strat ((ys ++ [b]).take t.val) i ≠ (ys ++ [b])[t]).card =
      (Finset.univ.filter fun t : Fin (ys.length + 1) =>
        strat ((ys ++ [b]).take t.val) i ≠ (ys ++ [b])[t.val]'(by omega)).card := by
    refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      simpa [e] using ht
    · intro t₁ _ t₂ _ h
      exact e.injective h
    · intro t ht
      refine ⟨e.symm t, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      simpa [e] using ht
  rw [hcard]
  have hsplit :
      (Finset.univ.filter fun t : Fin (ys.length + 1) =>
        strat ((ys ++ [b]).take t.val) i ≠ (ys ++ [b])[t.val]'(by omega)).card =
      (Finset.univ.filter fun t : Fin ys.length =>
        strat ((ys ++ [b]).take t.val) i ≠ (ys ++ [b])[t.val]'(by omega)).card +
      (if strat ((ys ++ [b]).take ys.length) i ≠ (ys ++ [b])[ys.length]'(by omega)
        then 1 else 0) := by
    have hsum := Fin.sum_univ_castSucc (n := ys.length) (f := fun t : Fin (ys.length + 1) =>
      if strat ((ys ++ [b]).take t.val) i ≠ (ys ++ [b])[t.val]'(by omega) then (1 : ℕ) else 0)
    simp only [Finset.card_filter]
    simpa [Fin.val_castSucc, Fin.val_last] using hsum
  rw [hsplit]
  congr 1
  · congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have ht : t.val < ys.length := t.isLt
    rw [List.take_append_of_le_length (Nat.le_of_lt ht)]
    rw [List.getElem_append_left ht]
    rfl
  · have htake : (ys ++ [b]).take ys.length = ys := by simp
    have hget : (ys ++ [b])[ys.length]'(by omega) = b := by simp
    rw [htake, hget]

lemma mismatchCount_le_length {m : ℕ} (strat : FeedbackStrategy m)
    (ys : List Bool) (i : Fin m) :
    mismatchCount strat ys i ≤ ys.length := by
  unfold mismatchCount
  calc
    (Finset.univ.filter fun t : Fin ys.length => strat (ys.take t.val) i ≠ ys[t]).card
      ≤ (Finset.univ : Finset (Fin ys.length)).card := Finset.card_filter_le _ _
    _ = ys.length := by simp

/-- Centered discrepancy state `x_i(t) = t - 2 c_i(t)`. -/
def centeredState {m : ℕ} (strat : FeedbackStrategy m) (ys : List Bool) (i : Fin m) : ℝ :=
  (ys.length : ℝ) - 2 * (mismatchCount strat ys i : ℝ)

@[simp] lemma centeredState_nil {m : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    centeredState strat [] i = 0 := by
  simp [centeredState]

lemma centeredState_append_singleton {m : ℕ} (strat : FeedbackStrategy m)
    (ys : List Bool) (b : Bool) (i : Fin m) :
    centeredState strat (ys ++ [b]) i =
      centeredState strat ys i + signVal b * signVal (strat ys i) := by
  unfold centeredState
  rw [mismatchCount_append_singleton, List.length_append, List.length_singleton]
  cases hb : b <;> cases hs : strat ys i <;> simp [signVal] <;> ring

/-- Canonical tie-breaking total order by `(mismatchCount, index)`. -/
def mismatchLe {m : ℕ} (strat : FeedbackStrategy m) (ys : List Bool) (i j : Fin m) : Prop :=
  mismatchCount strat ys i < mismatchCount strat ys j ∨
    (mismatchCount strat ys i = mismatchCount strat ys j ∧ i.val ≤ j.val)

instance {m : ℕ} (strat : FeedbackStrategy m) (ys : List Bool) :
    DecidableRel (mismatchLe strat ys) := by
  intro i j
  unfold mismatchLe
  infer_instance

lemma mismatchLe_refl {m : ℕ} (strat : FeedbackStrategy m) (ys : List Bool) (i : Fin m) :
    mismatchLe strat ys i i := by
  right; exact ⟨rfl, le_rfl⟩

instance {m : ℕ} (strat : FeedbackStrategy m) (ys : List Bool) :
    IsTrans (Fin m) (mismatchLe strat ys) := ⟨by
  intro i j k hij hjk
  rcases hij with h1 | ⟨h1, h2⟩ <;> rcases hjk with h3 | ⟨h3, h4⟩
  · left; exact lt_trans h1 h3
  · left; omega
  · left; omega
  · right; exact ⟨h1.trans h3, le_trans h2 h4⟩⟩

instance {m : ℕ} (strat : FeedbackStrategy m) (ys : List Bool) :
    Std.Antisymm (mismatchLe strat ys) := ⟨by
  intro i j hij hji
  rcases hij with h1 | ⟨h1, h2⟩ <;> rcases hji with h3 | ⟨h3, h4⟩
  · omega
  · omega
  · omega
  · exact Fin.ext (le_antisymm h2 h4)⟩

instance {m : ℕ} (strat : FeedbackStrategy m) (ys : List Bool) :
    Std.Total (mismatchLe strat ys) := ⟨by
  intro i j
  rcases lt_trichotomy (mismatchCount strat ys i) (mismatchCount strat ys j) with h | h | h
  · left; left; exact h
  · rcases le_total i.val j.val with hij | hji
    · left; right; exact ⟨h, hij⟩
    · right; right; exact ⟨h.symm, hji⟩
  · right; left; exact h⟩

/-- Minimum-mismatch `L`-list decoder: returns the `L` messages with smallest
mismatch count (breaking ties by message index). -/
def minMismatchListDecoder {m : ℕ} (strat : FeedbackStrategy m) (L : ℕ) : ListDecoder m :=
  fun ys => ((Finset.univ.sort (mismatchLe strat ys)).take L).toFinset

lemma card_minMismatchListDecoder_le {m : ℕ} (strat : FeedbackStrategy m) (L : ℕ) (ys : List Bool) :
    (minMismatchListDecoder strat L ys).card ≤ L := by
  unfold minMismatchListDecoder
  calc
    (((Finset.univ.sort (mismatchLe strat ys)).take L).toFinset).card
      ≤ ((Finset.univ.sort (mismatchLe strat ys)).take L).length := List.toFinset_card_le _
    _ ≤ L := List.length_take_le L _

/-- If at most `L` messages have mismatch count `≤ e`, then every message with
mismatch count `≤ e` is guaranteed to lie in `minMismatchListDecoder strat L ys`. -/
lemma mem_minMismatchListDecoder_of_card_le {m : ℕ} (strat : FeedbackStrategy m)
    (L : ℕ) (ys : List Bool) (e : ℝ)
    (hcard : (Finset.univ.filter fun j : Fin m => (mismatchCount strat ys j : ℝ) ≤ e).card ≤ L)
    {i : Fin m} (hi : (mismatchCount strat ys i : ℝ) ≤ e) :
    i ∈ minMismatchListDecoder strat L ys := by
  unfold minMismatchListDecoder
  set l := Finset.univ.sort (mismatchLe strat ys)
  have hnodup : l.Nodup := Finset.sort_nodup _ _
  have hsorted : l.Pairwise (mismatchLe strat ys) := Finset.pairwise_sort _ _
  have hmem : i ∈ l := (Finset.mem_sort _).2 (Finset.mem_univ i)
  rw [List.mem_toFinset]
  rcases List.mem_iff_getElem.1 hmem with ⟨idx, hidx, hget⟩
  by_cases hlt : idx < L
  · rw [List.mem_iff_getElem]
    refine ⟨idx, ?_, ?_⟩
    · rw [List.length_take]; exact Nat.lt_min.2 ⟨hlt, hidx⟩
    · rw [List.getElem_take]; exact hget
  · exfalso
    have hLle : L ≤ idx := Nat.le_of_not_lt hlt
    have hL1 : L + 1 ≤ l.length := by omega
    let S : Finset (Fin m) := (l.take (L + 1)).toFinset
    have hScard : S.card = L + 1 := by
      have hnd : (l.take (L + 1)).Nodup := hnodup.take
      rw [List.toFinset_card_of_nodup hnd, List.length_take, Nat.min_eq_left hL1]
    have hsub : S ⊆ Finset.univ.filter fun j : Fin m => (mismatchCount strat ys j : ℝ) ≤ e := by
      intro j hj
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ j, ?_⟩
      rw [List.mem_toFinset, List.mem_iff_getElem] at hj
      rcases hj with ⟨k, hk, hkj⟩
      have hk_lt : k < L + 1 := by
        rw [List.length_take] at hk; exact (Nat.lt_min.1 hk).1
      have hk_len : k < l.length := by omega
      have hkj' : l[k]'hk_len = j := by
        simpa [List.getElem_take] using hkj
      have hle_rel : mismatchLe strat ys j i := by
        by_cases hkeq : k = idx
        · subst hkeq
          have : j = i := by rw [← hkj', hget]
          subst this; exact mismatchLe_refl strat ys j
        · have hklt : k < idx := by omega
          have hp := (List.pairwise_iff_getElem.1 hsorted) k idx hk_len hidx hklt
          rwa [hkj', hget] at hp
      have hmc : mismatchCount strat ys j ≤ mismatchCount strat ys i := by
        rcases hle_rel with h | ⟨h, _⟩
        · exact Nat.le_of_lt h
        · exact le_of_eq h
      have hmcR : (mismatchCount strat ys j : ℝ) ≤ (mismatchCount strat ys i : ℝ) := by
        exact_mod_cast hmc
      exact le_trans hmcR hi
    have hle := Finset.card_le_card hsub
    omega

end FeedbackListDecoding
