module

public import FeedbackListDecoding.Converse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Positive-Rate Adversarial List-Decoding Capacity: Converse & Analytics (G4L-CAPACITY)

This module formalizes:
1. Exact textbook definitions of `AdmissibleListCode`, `maxListCodeSize` (`M_L(n, e)`),
   the primal capacity curve `optListCapacity` (Eq. (1) LHS), and the dual capacity
   `dualListCapacity` (Eq. (1) RHS).
2. **Lemma 2 (Finite-length converse, Eq. (4)):**
   If `a + ⌈ρ_L (n - j)⌉ ≤ ⌊e n⌋`, then `M_L(n, e) * ∑_{v ≤ a} C(j, v) ≤ (W - 1) 2^j`,
   directly reusing the inductive virtual adversary `runVirtualAdvOnStrat` from `Converse.lean`.
3. **Asymptotic Converse:** `log2 (M_L(n, e)) / n ≤ optListCapacity L e + ε` eventually.
4. **Section 6 Exact Duality & Piecewise Characterization (Eqs. (1), (2), (14)):**
   A root `λ_* > 0` with `ln(cosh λ_*) = λ_* / W`, `t_* = (1 + exp(2 λ_*))⁻¹ ∈ (0, ρ_L)`,
   with equal primal and dual values. The two branches are $1-h_2(e)$ for $e\le t_*$
   and $(2\lambda_*/\ln 2)(\rho_L-e)$ above the transition.
-/

@[expose] public section

namespace FeedbackListDecoding

open scoped BigOperators

/-! ### 1. Core Capacity Definitions & Equivalence with List Decoders -/

/-- Base-2 logarithm. -/
noncomputable def log2 (x : ℝ) : ℝ := Real.log x / Real.log 2

lemma log2_pos_denom : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma log2_two_rpow (x : ℝ) : log2 ((2 : ℝ) ^ x) = x := by
  unfold log2
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  field_simp [ne_of_gt log2_pos_denom]

lemma log2_two_pow (n : ℕ) : log2 ((2 : ℝ) ^ n) = (n : ℝ) := by
  rw [← Real.rpow_natCast, log2_two_rpow]

lemma log2_mul {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y := by
  unfold log2; rw [Real.log_mul hx hy, add_div]

lemma log2_div {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y := by
  unfold log2; rw [Real.log_div hx hy, sub_div]

lemma log2_le_log2 {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (le_of_lt log2_pos_denom)

/-- Binary entropy in bits `h₂(x) = -x log₂ x - (1 - x) log₂ (1 - x)` with `0 log₂ 0 = 0`. -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  -(x * log2 x + (1 - x) * log2 (1 - x))

@[simp] lemma binEntropy_zero : binEntropy 0 = 0 := by simp [binEntropy, log2]
@[simp] lemma binEntropy_one : binEntropy 1 = 0 := by simp [binEntropy, log2]

lemma binEntropy_half : binEntropy (1 / 2) = 1 := by
  unfold binEntropy log2
  have h : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h, one_div, Real.log_inv]
  have hne : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
  field_simp [hne]
  ring

/-- A message count `m` is `(L, n, e)`-admissible if there exists a deterministic causal
feedback strategy guaranteeing that on every received transcript `ys` of length `n`,
at most `L` messages have mismatch count `≤ ⌊e n⌋` (equivalently, the `(L+1)`-th smallest
mismatch count is strictly greater than `⌊e n⌋`, and `m ≤ L` automatically succeeds). -/
def AdmissibleListCode (L n : ℕ) (e : ℝ) (m : ℕ) : Prop :=
  ∃ strat : FeedbackStrategy m,
    ∀ ys : List Bool, ys.length = n →
      (Finset.univ.filter fun i : Fin m =>
        (mismatchCount strat ys i : ℤ) ≤ ⌊e * (n : ℝ)⌋).card ≤ L

/-- Equivalence with the explicit `(strat, dec)` list-decoder formulation. -/
theorem admissibleListCode_iff_exists_decoder (L n : ℕ) (e : ℝ) (m : ℕ) :
    AdmissibleListCode L n e m ↔
      ∃ (strat : FeedbackStrategy m) (dec : ListDecoder m),
        (∀ ys : List Bool, ys.length = n → (dec ys).card ≤ L) ∧
        (∀ (ys : List Bool) (i : Fin m), ys.length = n →
          (mismatchCount strat ys i : ℤ) ≤ ⌊e * (n : ℝ)⌋ → i ∈ dec ys) := by
  constructor
  · rintro ⟨strat, hstrat⟩
    refine ⟨strat, minMismatchListDecoder strat L,
        fun ys _ => card_minMismatchListDecoder_le strat L ys, ?_⟩
    intro ys i hlen hi
    have hcard := hstrat ys hlen
    have hfilt : (Finset.univ.filter fun j : Fin m => (mismatchCount strat ys j : ℝ) ≤
        (⌊e * (n : ℝ)⌋ : ℝ)) =
        (Finset.univ.filter fun j : Fin m => (mismatchCount strat ys j : ℤ) ≤ ⌊e * (n : ℝ)⌋) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact_mod_cast Iff.rfl
    refine mem_minMismatchListDecoder_of_card_le strat L ys (⌊e * (n : ℝ)⌋ : ℝ) ?_ ?_
    · rw [hfilt]; exact hcard
    · exact_mod_cast hi
  · rintro ⟨strat, dec, hdec_card, hdec_ok⟩
    refine ⟨strat, fun ys hlen => ?_⟩
    have hsub : (Finset.univ.filter fun i : Fin m =>
        (mismatchCount strat ys i : ℤ) ≤ ⌊e * (n : ℝ)⌋) ⊆ dec ys := by
      intro i hi
      exact hdec_ok ys i hlen (Finset.mem_filter.mp hi).2
    exact le_trans (Finset.card_le_card hsub) (hdec_card ys hlen)

/-- `m ≤ L` is automatically admissible for every `n` and `e`. -/
lemma admissibleListCode_of_le (L n : ℕ) (e : ℝ) {m : ℕ} (hm : m ≤ L) :
    AdmissibleListCode L n e m := by
  refine ⟨fun _ _ => false, fun ys _ => ?_⟩
  calc (Finset.univ.filter fun i : Fin m => _).card
      ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
    _ = m := by simp
    _ ≤ L := hm

/-- Maximum admissible message count `M_L(n, e)`. -/
noncomputable def maxListCodeSize (L n : ℕ) (e : ℝ) : ℕ :=
  sSup { m : ℕ | AdmissibleListCode L n e m }

/-- Primal conjectured capacity curve `C_L(e) = inf_{0 ≤ t ≤ e} ((ρ_L - e)/(ρ_L - t)) (1 - h₂(t))`
(Eq. (1) LHS). -/
noncomputable def optListCapacity (L : ℕ) (e : ℝ) : ℝ :=
  sInf { val : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) e,
    val = ((optRadius L - e) / (optRadius L - t)) * (1 - binEntropy t) }

/-- Dual capacity expression `sup_{λ > 0} ((1 - 2e)λ - max(λ/W, ln cosh λ)) / ln 2` (Eq. (1) RHS).
-/
noncomputable def dualListCapacity (L : ℕ) (e : ℝ) : ℝ :=
  (1 / Real.log 2) *
    sSup { val : ℝ | ∃ lam : ℝ, 0 < lam ∧
      val = (1 - 2 * e) * lam - max (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam)) }

/-! ### 2. Flip-to-Output Bijection on `List Bool` and Lemma 2 (Finite Converse, Eq. (4)) -/

/-- Convert `Fin j → Bool` directly to a length-`j` `List Bool`. -/
def vecToList {j : ℕ} (y : Fin j → Bool) : List Bool := List.ofFn y

lemma vecToList_snoc {j : ℕ} (y₀ : Fin j → Bool) (b : Bool) :
    vecToList (Fin.snoc y₀ b) = vecToList y₀ ++ [b] := by
  unfold vecToList
  rw [List.ofFn_succ']
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Inverse map recovering the flip-indicator vector `Fin j → Bool` from an output vector `y`. -/
def outputVecToFlip {m j : ℕ} (strat : FeedbackStrategy m) (i : Fin m)
    (y : Fin j → Bool) : Fin j → Bool :=
  fun t => decide (strat ((vecToList y).take t.val) i ≠ y t)

/-- Output vector corresponding to flip vector `z : Fin j → Bool`. -/
def flipToOutputVec {m : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    ∀ {j : ℕ}, (Fin j → Bool) → (Fin j → Bool)
  | 0, z => z
  | j + 1, z =>
    let y₀ := flipToOutputVec strat i (Fin.init z)
    let pred := strat (vecToList y₀) i
    Fin.snoc y₀ (if z (Fin.last j) then !pred else pred)

lemma outputVecToFlip_snoc_init {m j : ℕ} (strat : FeedbackStrategy m) (i : Fin m)
    (y₀ : Fin j → Bool) (b : Bool) :
    Fin.init (outputVecToFlip strat i (Fin.snoc y₀ b)) = outputVecToFlip strat i y₀ := by
  ext t
  simp only [Fin.init, outputVecToFlip, vecToList_snoc, Fin.snoc_castSucc, Fin.val_castSucc]
  have hlen : (vecToList y₀).length = j := by simp [vecToList]
  have ht : t.val ≤ (vecToList y₀).length := by omega
  rw [List.take_append_of_le_length ht]

lemma outputVecToFlip_flipToOutputVec {m : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    ∀ {j : ℕ} (z : Fin j → Bool), outputVecToFlip strat i (flipToOutputVec strat i z) = z
  | 0, z => by ext t; exact Fin.elim0 t
  | j + 1, z => by
    have hinit := outputVecToFlip_snoc_init strat i (flipToOutputVec strat i (Fin.init z))
      (if z (Fin.last j) then !(strat (vecToList (flipToOutputVec strat i (Fin.init z))) i)
       else strat (vecToList (flipToOutputVec strat i (Fin.init z))) i)
    rw [outputVecToFlip_flipToOutputVec strat i (Fin.init z)] at hinit
    ext t
    refine Fin.lastCases ?_ (fun t₀ => ?_) t
    · simp only [flipToOutputVec, outputVecToFlip, vecToList_snoc, Fin.snoc_last]
      have htake : (vecToList (flipToOutputVec strat i (Fin.init z)) ++
          [if z (Fin.last j) = true then !strat (vecToList (flipToOutputVec strat i (Fin.init z))) i
           else strat (vecToList (flipToOutputVec strat i (Fin.init z))) i]).take j =
          vecToList (flipToOutputVec strat i (Fin.init z)) := by
        have hlen : (vecToList (flipToOutputVec strat i (Fin.init z))).length = j := by
          simp [vecToList]
        rw [List.take_append_of_le_length (le_of_eq hlen.symm),
            List.take_of_length_le (le_of_eq hlen)]
      rw [show (Fin.last j).val = j from rfl, htake]
      cases strat (vecToList (flipToOutputVec strat i (Fin.init z))) i <;>
        cases z (Fin.last j) <;> rfl
    · have ht := congrFun hinit t₀
      simpa [Fin.init, flipToOutputVec] using ht

lemma flipToOutputVec_outputVecToFlip {m : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    ∀ {j : ℕ} (y : Fin j → Bool), flipToOutputVec strat i (outputVecToFlip strat i y) = y
  | 0, y => by ext t; exact Fin.elim0 t
  | j + 1, y => by
    have hy : y = Fin.snoc (Fin.init y) (y (Fin.last j)) := (Fin.snoc_init_self y).symm
    conv_lhs => rw [hy]
    simp only [flipToOutputVec]
    rw [outputVecToFlip_snoc_init, flipToOutputVec_outputVecToFlip strat i (Fin.init y)]
    conv_rhs => rw [hy]
    congr 1
    simp only [outputVecToFlip, vecToList_snoc, Fin.snoc_last]
    have htake : (vecToList (Fin.init y) ++ [y (Fin.last j)]).take j = vecToList (Fin.init y) := by
      have hlen : (vecToList (Fin.init y)).length = j := by simp [vecToList]
      rw [List.take_append_of_le_length (le_of_eq hlen.symm),
          List.take_of_length_le (le_of_eq hlen)]
    rw [show (Fin.last j).val = j from rfl, htake]
    cases strat (vecToList (Fin.init y)) i <;> cases y (Fin.last j) <;> rfl

/-- Bijection between flip vectors and output vectors for a fixed message `i`. -/
def flipVecEquiv {m j : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    (Fin j → Bool) ≃ (Fin j → Bool) where
  toFun := flipToOutputVec strat i
  invFun := outputVecToFlip strat i
  left_inv := outputVecToFlip_flipToOutputVec strat i
  right_inv := flipToOutputVec_outputVecToFlip strat i

lemma mismatchCount_vecToList_eq_card_flip {m j : ℕ} (strat : FeedbackStrategy m) (i : Fin m)
    (y : Fin j → Bool) :
    mismatchCount strat (vecToList y) i =
      (Finset.univ.filter fun t : Fin j => outputVecToFlip strat i y t = true).card := by
  unfold mismatchCount outputVecToFlip
  have hlen : (vecToList y).length = j := by simp [vecToList]
  let e : Fin (vecToList y).length ≃ Fin j := finCongr hlen
  refine Finset.card_bij (fun t _ => e t) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ht ⊢
    have hget : (vecToList y)[t] = y (e t) := by
      change (List.ofFn y)[t.val] = y (e t)
      simp [e]; rfl
    rw [← hget]
    simpa [e] using ht
  · intro t1 _ t2 _ h; exact e.injective h
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at ht
    refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hget : (vecToList y)[e.symm t] = y t := by
      change (List.ofFn y)[(e.symm t).val] = y t
      simp [e]
    rw [hget]
    simpa [e] using ht

/-- Count of length-`j` boolean vectors with Hamming weight `k` equals `C(j, k)`. -/
lemma card_vec_weight (j k : ℕ) :
    (Finset.univ.filter fun z : Fin j → Bool =>
      (Finset.univ.filter fun t : Fin j => z t = true).card = k).card = Nat.choose j k := by
  let e : (Fin j → Bool) ≃ Finset (Fin j) :=
    { toFun := fun z => Finset.univ.filter fun t => z t = true
      invFun := fun s t => decide (t ∈ s)
      left_inv := fun z => by ext t; cases h : z t <;> simp [h]
      right_inv := fun s => by ext t; simp }
  have hbij : (Finset.univ.filter fun z : Fin j → Bool => (e z).card = k).card =
      ((Finset.univ : Finset (Finset (Fin j))).filter fun s => s.card = k).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz; simpa using hz
    · intro z1 _ z2 _ h; exact e.injective h
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      exact ⟨e.symm s, by simp [hs], e.apply_symm_apply s⟩
  have hpow : ((Finset.univ : Finset (Finset (Fin j))).filter fun s => s.card = k) =
      Finset.powersetCard k (Finset.univ : Finset (Fin j)) := by
    ext s; simp [Finset.mem_powersetCard]
  calc (Finset.univ.filter fun z : Fin j → Bool =>
          (Finset.univ.filter fun t : Fin j => z t = true).card = k).card
      = (Finset.univ.filter fun z : Fin j → Bool => (e z).card = k).card := rfl
    _ = ((Finset.univ : Finset (Finset (Fin j))).filter fun s => s.card = k).card := hbij
    _ = Nat.choose j k := by rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Exact count of length-`j` transcripts giving message `i` at most `a` mismatches:
equals `∑_{v=0}^a C(j, v)`. -/
lemma card_output_mismatch_le_eq_sum_choose {m j : ℕ} (strat : FeedbackStrategy m)
    (i : Fin m) (a : ℕ) :
    (Finset.univ.filter fun y : Fin j → Bool => mismatchCount strat (vecToList y) i ≤ a).card =
      ∑ v ∈ Finset.range (a + 1), Nat.choose j v := by
  have hpart : (Finset.univ.filter fun y : Fin j →
      Bool => mismatchCount strat (vecToList y) i ≤ a) =
      (Finset.range (a + 1)).biUnion
        (fun v => Finset.univ.filter fun y : Fin j →
            Bool => mismatchCount strat (vecToList y) i = v) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hle; exact ⟨mismatchCount strat (vecToList y) i, by omega, rfl⟩
    · rintro ⟨v, hv, heq⟩; omega
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [← card_vec_weight j v]
    refine Finset.card_bij (fun y _ => outputVecToFlip strat i y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rwa [← mismatchCount_vecToList_eq_card_flip]
    · intro y1 _ y2 _ h; exact (flipVecEquiv strat i).symm.injective h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨flipToOutputVec strat i z, ?_, outputVecToFlip_flipToOutputVec strat i z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mismatchCount_vecToList_eq_card_flip, outputVecToFlip_flipToOutputVec]
      exact hz
  · intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro y hyu hyv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hyu hyv
    exact huv (hyu.symm.trans hyv)

/-- Exact double-counting identity over all `2^j` prefixes `y₁ : Fin j → Bool`. -/
lemma sum_prefix_le_eq_mul_sum_choose {m j : ℕ} (strat : FeedbackStrategy m) (a : ℕ) :
    ∑ y₁ : Fin j → Bool,
      (Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y₁) i ≤ a).card =
      m * ∑ v ∈ Finset.range (a + 1), Nat.choose j v := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ i : Fin m,
      ∑ y₁ : Fin j → Bool, (if mismatchCount strat (vecToList y₁) i ≤ a then (1 : ℕ) else 0) =
        ∑ v ∈ Finset.range (a + 1), Nat.choose j v := by
    intro i
    rw [← Finset.card_filter]
    exact card_output_mismatch_le_eq_sum_choose strat i a
  simp [hinner]

/-- Additivity of `mismatchCount` across prefix `ys₁` and suffix `ys₂`. -/
lemma mismatchCount_append {m : ℕ} (strat : FeedbackStrategy m)
    (ys₁ ys₂ : List Bool) (i : Fin m) :
    mismatchCount strat (ys₁ ++ ys₂) i =
      mismatchCount strat ys₁ i + mismatchCount (fun y₂ => strat (ys₁ ++ y₂)) ys₂ i := by
  induction ys₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton ys₂ b ih =>
    rw [← List.append_assoc, mismatchCount_append_singleton, mismatchCount_append_singleton, ih]
    omega

/-- Universal Hamming bound at `j = n`: for any `e ≥ 0` and `a : ℕ` with `(a : ℤ) ≤ ⌊e n⌋`,
`m * ∑_{v ≤ a} C(n, v) ≤ L * 2^n`. In particular `m ≤ L * 2^n`, proving boundedness of `M_L(n, e)`.
-/
lemma admissibleListCode_full_hamming {L n m a : ℕ} {e : ℝ}
    (hadm : AdmissibleListCode L n e m) (ha : (a : ℤ) ≤ ⌊e * (n : ℝ)⌋) :
    m * (∑ v ∈ Finset.range (a + 1), Nat.choose n v) ≤ L * 2 ^ n := by
  obtain ⟨strat, hstrat⟩ := hadm
  rw [← sum_prefix_le_eq_mul_sum_choose strat a]
  have hper : ∀ y : Fin n → Bool,
      (Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y) i ≤ a).card ≤ L := by
    intro y
    have hsub : (Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y) i ≤ a) ⊆
        (Finset.univ.filter fun i : Fin m =>
          (mismatchCount strat (vecToList y) i : ℤ) ≤ ⌊e * (n : ℝ)⌋) := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      have hiZ : (mismatchCount strat (vecToList y) i : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr hi
      exact le_trans hiZ ha
    exact le_trans (Finset.card_le_card hsub) (hstrat (vecToList y) (by simp [vecToList]))
  calc ∑ y : Fin n → Bool,
        (Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y) i ≤ a).card
      ≤ ∑ _y : Fin n → Bool, L := Finset.sum_le_sum fun y _ => hper y
    _ = L * 2 ^ n := by simp [Fintype.card_pi, mul_comm]

lemma admissibleListCode_bddAbove {L n : ℕ} {e : ℝ} (he0 : 0 ≤ e) :
    BddAbove { m : ℕ | AdmissibleListCode L n e m } := by
  refine ⟨L * 2 ^ n, fun m hm => ?_⟩
  have h0 : ((0 : ℕ) : ℤ) ≤ ⌊e * (n : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
  have h := admissibleListCode_full_hamming hm h0
  simpa using h

lemma maxListCodeSize_admissible {L n : ℕ} {e : ℝ} (he0 : 0 ≤ e) :
    AdmissibleListCode L n e (maxListCodeSize L n e) := by
  have hne : ({ m : ℕ | AdmissibleListCode L n e m }).Nonempty :=
    ⟨L, admissibleListCode_of_le L n e le_rfl⟩
  exact Nat.sSup_mem hne (admissibleListCode_bddAbove he0)

lemma le_maxListCodeSize {L n m : ℕ} {e : ℝ} (he0 : 0 ≤ e)
    (hadm : AdmissibleListCode L n e m) : m ≤ maxListCodeSize L n e :=
  le_csSup (admissibleListCode_bddAbove he0) hadm

/-- **Lemma 2 (Finite-length converse, Equation (4) of G4L-CAPACITY).**
If `j ≤ n` and `a + ⌈ρ_L (n - j)⌉ ≤ ⌊e n⌋`, then
`maxListCodeSize L n e * ∑_{v=0}^a C(j, v) ≤ (totalWeight L - 1) * 2^j`. -/
theorem list_capacity_finite_converse {L n j a : ℕ} {e : ℝ} (he0 : 0 ≤ e)
    (hjn : j ≤ n)
    (hcond : (a : ℤ) + ⌈optRadius L * ((n - j : ℕ) : ℝ)⌉ ≤ ⌊e * (n : ℝ)⌋) :
    maxListCodeSize L n e * (∑ v ∈ Finset.range (a + 1), Nat.choose j v) ≤
      (totalWeight L - 1) * 2 ^ j := by
  set m := maxListCodeSize L n e
  obtain ⟨strat, hstrat⟩ := maxListCodeSize_admissible (L := L) (n := n) he0
  by_contra hgt; push Not at hgt
  -- By double counting & pigeonhole, some prefix `y₁ : Fin j → Bool` has ≥ `totalWeight L` messages
  -- with ≤ `a` mismatches
  rw [← sum_prefix_le_eq_mul_sum_choose strat a] at hgt
  have hex_y1 : ∃ y₁ : Fin j → Bool,
      totalWeight L ≤ (Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y₁) i ≤
          a).card := by
    by_contra hall; push Not at hall
    have hsum_le :
        ∑ y₁ : Fin j → Bool,
          (Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y₁) i ≤ a).card ≤
        (totalWeight L - 1) * 2 ^ j := by
      have h1 : ∀ y₁ : Fin j → Bool,
          (Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y₁) i ≤ a).card ≤
            totalWeight L - 1 := fun y₁ => by have := hall y₁; omega
      calc ∑ y₁ : Fin j → Bool,
            (Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y₁) i ≤ a).card
          ≤ ∑ _y₁ : Fin j → Bool, (totalWeight L - 1) := Finset.sum_le_sum fun y₁ _ => h1 y₁
        _ = (totalWeight L - 1) * 2 ^ j := by simp [Fintype.card_pi, mul_comm]
    exact not_le_of_gt hgt hsum_le
  obtain ⟨y₁, hy₁_card⟩ := hex_y1
  set S := Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y₁) i ≤ a
  have hW_le : 2 ^ (L + 1) - 1 ≤ S.card := by simpa [totalWeight] using hy₁_card
  obtain ⟨S0, hS0_sub, hS0_card⟩ := Finset.exists_subset_card_eq hW_le
  -- Run the Phase-2 inductive virtual adversary (`Converse.lean`) on `S0` for `n - j` steps
  let strat2 : FeedbackStrategy m := fun y₂ => strat (vecToList y₁ ++ y₂)
  set theta : ℤ := ⌈optRadius L * ((n - j : ℕ) : ℝ)⌉
  have hinit := initVirtualAdv_inv (N := n - j) hS0_card
  have hspec := runVirtualAdvOnStrat_spec strat2 (n - j) [] (initVirtualAdv S0 L) hinit (fun _ => by
    simp [initVirtualAdv])
  set out := runVirtualAdvOnStrat strat2 theta (n - j) [] (initVirtualAdv S0 L)
  have hfin := virtualAdvInv_final_card hspec.2.1
  let ys := vecToList y₁ ++ out.1
  have hys_len : ys.length = n := by
    have h1 : (vecToList y₁).length = j := by simp [vecToList]
    have h2 : out.1.length = n - j := by simpa using hspec.1
    simp [ys, h1, h2]; omega
  have hsub_bad : (S0.filter fun i => (out.2.counts i : ℤ) ≤ theta) ⊆
      (Finset.univ.filter fun i : Fin m => (mismatchCount strat ys i : ℤ) ≤ ⌊e * (n : ℝ)⌋) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have hiS : i ∈ S := hS0_sub hi.1
    have hi_pre : mismatchCount strat (vecToList y₁) i ≤ a := (Finset.mem_filter.mp hiS).2
    have hi_suf : (mismatchCount strat2 out.1 i : ℤ) ≤ theta := by
      simpa [hspec.2.2 i] using hi.2
    have hadd : mismatchCount strat ys i =
        mismatchCount strat (vecToList y₁) i + mismatchCount strat2 out.1 i :=
      mismatchCount_append strat (vecToList y₁) out.1 i
    rw [hadd, Nat.cast_add]
    have hi_preZ : (mismatchCount strat (vecToList y₁) i : ℤ) ≤ (a : ℤ) := Int.ofNat_le.mpr hi_pre
    omega
  have hcard_le := le_trans hfin (Finset.card_le_card hsub_bad)
  have hcard_adm := hstrat ys hys_len
  have hcontra : L + 1 ≤ L := le_trans hcard_le hcard_adm
  omega

/-! ### 3. Elementary Max-Term Binomial Lower Bound & Binary Entropy Continuity -/

lemma continuousOn_mul_log_nonneg :
    ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Ici 0) := by
  intro x hx
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hx) with rfl | hpos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) ((ε / 2) ^ 2), lt_min (by norm_num) (by positivity), fun y hy hdist => ?_⟩
    rw [Real.dist_eq]
    simp only [Real.log_zero, mul_zero, sub_zero]
    have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hy0] at hdist
    rcases eq_or_lt_of_le hy0 with rfl | hypos
    · simpa using hε
    · have hy_lt1 : y < 1 := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (by norm_num))
      have hlog_neg : Real.log y < 0 := Real.log_neg hypos hy_lt1
      have hsq_pos : 0 < Real.sqrt y := Real.sqrt_pos.2 hypos
      have hlog_inv : -Real.log y ≤ 2 / Real.sqrt y := by
        have h1 : Real.log (1 / Real.sqrt y) ≤ 1 / Real.sqrt y - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        have h2 : Real.log (1 / Real.sqrt y) = -(1 / 2) * Real.log y := by
          rw [one_div, Real.log_inv, Real.log_sqrt (le_of_lt hypos)]; ring
        have h3 : 2 * (1 / Real.sqrt y) = 2 / Real.sqrt y := by ring
        linarith
      have hprod : |y * Real.log y| ≤ 2 * Real.sqrt y := by
        rw [abs_of_neg (mul_neg_of_pos_of_neg hypos hlog_neg), ← mul_neg]
        have hmul := mul_le_mul_of_nonneg_left hlog_inv (le_of_lt hypos)
        have hcancel : y * (2 / Real.sqrt y) = 2 * Real.sqrt y := by
          have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt (le_of_lt hypos)
          field_simp [ne_of_gt hsq_pos]
          nlinarith [hsq]
        linarith
      have hsq_lt : Real.sqrt y < ε / 2 := by
        have hy_lt : y < (ε / 2) ^ 2 := lt_of_lt_of_le hdist (min_le_right _ _)
        calc Real.sqrt y < Real.sqrt ((ε / 2) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hypos) hy_lt
          _ = ε / 2 := Real.sqrt_sq (by linarith)
      linarith
  · exact ((continuousAt_id).mul (Real.continuousAt_log (ne_of_gt hpos))).continuousWithinAt

lemma continuousOn_binEntropy : ContinuousOn binEntropy (Set.Icc 0 1) := by
  unfold binEntropy log2
  have h1 : ContinuousOn (fun x : ℝ => x * (Real.log x / Real.log 2)) (Set.Icc 0 1) := by
    have hrew : (fun x : ℝ => x * (Real.log x / Real.log 2)) =
        fun x => (x * Real.log x) / Real.log 2 := by ext x; ring
    rw [hrew]
    exact (continuousOn_mul_log_nonneg.mono fun _ (hx : _ ∈ Set.Icc (0 : ℝ) 1) => hx.1).div_const _
  have h2 : ContinuousOn (fun x : ℝ => (1 - x) * (Real.log (1 -
      x) / Real.log 2)) (Set.Icc 0 1) := by
    have hrew : (fun x : ℝ => (1 - x) * (Real.log (1 - x) / Real.log 2)) =
        fun x => ((1 - x) * Real.log (1 - x)) / Real.log 2 := by ext x; ring
    rw [hrew]
    have hcomp : ContinuousOn (fun x : ℝ => (1 - x) * Real.log (1 - x)) (Set.Icc 0 1) :=
      continuousOn_mul_log_nonneg.comp (continuousOn_const.sub continuousOn_id)
        (fun x hx => Set.mem_Ici.mpr (by linarith [hx.2]))
    exact hcomp.div_const _
  exact (h1.add h2).neg

lemma binom_term_le_mode {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    let q : ℝ := (k : ℝ) / (j : ℝ)
    ∀ r : ℕ, r ≤ j →
      (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r) ≤
        (Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k) := by
  intro q
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
  have hq0 : 0 < q := div_pos (Nat.cast_pos.2 hk0) hj_pos
  have hq1 : q < 1 := by
    dsimp [q]; rw [div_lt_one hj_pos]; exact_mod_cast hkj
  have h1mq : 0 < 1 - q := by linarith
  have hstep_up : ∀ s : ℕ, s < k →
      (Nat.choose j s : ℝ) * q ^ s * (1 - q) ^ (j - s) ≤
        (Nat.choose j (s + 1) : ℝ) * q ^ (s + 1) * (1 - q) ^ (j - (s + 1)) := by
    intro s hsk
    have hsj : s < j := lt_trans hsk hkj
    have hch : ((s + 1 : ℕ) : ℝ) * (Nat.choose j (s + 1) : ℝ) =
        ((j - s : ℕ) : ℝ) * (Nat.choose j s : ℝ) := by
      have hnat : (s + 1) * Nat.choose j (s + 1) = (j - s) * Nat.choose j s := by
        have := Nat.choose_succ_right_eq j s; linarith
      exact_mod_cast hnat
    have hsub : j - s = (j - (s + 1)) + 1 := by omega
    rw [hsub, pow_succ (1 - q), pow_succ q]
    have h1 : (Nat.choose j s : ℝ) * q ^ s * ((1 - q) ^ (j - (s + 1)) * (1 - q)) =
        ((Nat.choose j s : ℝ) * (1 - q)) * (q ^ s * (1 - q) ^ (j - (s + 1))) := by ring
    have h2 : (Nat.choose j (s + 1) : ℝ) * (q ^ s * q) * (1 - q) ^ (j - (s + 1)) =
        ((Nat.choose j (s + 1) : ℝ) * q) * (q ^ s * (1 - q) ^ (j - (s + 1))) := by ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg
        (le_of_lt hq0) _) (pow_nonneg (le_of_lt h1mq) _))
    have hs1_pos : (0 : ℝ) < (s + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos s)
    have hratio : ((s + 1 : ℕ) : ℝ) * (1 - q) ≤ ((j - s : ℕ) : ℝ) * q := by
      dsimp [q]
      rw [Nat.cast_sub (le_of_lt hsj)]
      have hmul : ((s + 1 : ℕ) : ℝ) * ((j : ℝ) - (k : ℝ)) ≤ ((j : ℝ) - (s : ℝ)) * (k : ℝ) := by
        have hnat : (s + 1) * (j - k) ≤ (j - s) * k := by
          zify [le_of_lt hkj, le_of_lt hsj]
          have h1' : (s : ℤ) + 1 ≤ k := by omega
          have h2' : (k : ℤ) ≤ j := by omega
          nlinarith
        have hcast : (((s + 1) * (j - k) : ℕ) : ℝ) ≤ (((j - s) * k : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        simpa [Nat.cast_sub (le_of_lt hkj), Nat.cast_sub (le_of_lt hsj)] using hcast
      have h1' : ((s + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (j : ℝ)) =
          ((s + 1 : ℕ) : ℝ) * ((j : ℝ) - (k : ℝ)) / (j : ℝ) := by field_simp [ne_of_gt hj_pos]
      have h2' : ((j : ℝ) - (s : ℝ)) * ((k : ℝ) / (j : ℝ)) =
          ((j : ℝ) - (s : ℝ)) * (k : ℝ) / (j : ℝ) := by ring
      rw [h1', h2']
      exact div_le_div_of_nonneg_right hmul (le_of_lt hj_pos)
    have hmul_ch := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg (Nat.choose j s))
    have hrew1 : ((s + 1 : ℕ) : ℝ) * (1 - q) * (Nat.choose j s : ℝ) =
        ((s + 1 : ℕ) : ℝ) * ((Nat.choose j s : ℝ) * (1 - q)) := by ring
    have hrew2 : ((j - s : ℕ) : ℝ) * q * (Nat.choose j s : ℝ) =
        ((s + 1 : ℕ) : ℝ) * ((Nat.choose j (s + 1) : ℝ) * q) := by
      calc ((j - s : ℕ) : ℝ) * q * (Nat.choose j s : ℝ)
          = (((j - s : ℕ) : ℝ) * (Nat.choose j s : ℝ)) * q := by ring
        _ = (((s + 1 : ℕ) : ℝ) * (Nat.choose j (s + 1) : ℝ)) * q := by rw [← hch]
        _ = ((s + 1 : ℕ) : ℝ) * ((Nat.choose j (s + 1) : ℝ) * q) := by ring
    rw [hrew1, hrew2] at hmul_ch
    exact le_of_mul_le_mul_left hmul_ch hs1_pos
  have hstep_dn : ∀ s : ℕ, k ≤ s → s < j →
      (Nat.choose j (s + 1) : ℝ) * q ^ (s + 1) * (1 - q) ^ (j - (s + 1)) ≤
        (Nat.choose j s : ℝ) * q ^ s * (1 - q) ^ (j - s) := by
    intro s hks hsj
    have hch : ((s + 1 : ℕ) : ℝ) * (Nat.choose j (s + 1) : ℝ) =
        ((j - s : ℕ) : ℝ) * (Nat.choose j s : ℝ) := by
      have hnat : (s + 1) * Nat.choose j (s + 1) = (j - s) * Nat.choose j s := by
        have := Nat.choose_succ_right_eq j s; linarith
      exact_mod_cast hnat
    have hsub : j - s = (j - (s + 1)) + 1 := by omega
    rw [hsub, pow_succ (1 - q), pow_succ q]
    have h1 : (Nat.choose j s : ℝ) * q ^ s * ((1 - q) ^ (j - (s + 1)) * (1 - q)) =
        ((Nat.choose j s : ℝ) * (1 - q)) * (q ^ s * (1 - q) ^ (j - (s + 1))) := by ring
    have h2 : (Nat.choose j (s + 1) : ℝ) * (q ^ s * q) * (1 - q) ^ (j - (s + 1)) =
        ((Nat.choose j (s + 1) : ℝ) * q) * (q ^ s * (1 - q) ^ (j - (s + 1))) := by ring
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (pow_nonneg
        (le_of_lt hq0) _) (pow_nonneg (le_of_lt h1mq) _))
    have hs1_pos : (0 : ℝ) < (s + 1 : ℕ) := Nat.cast_pos.2 (Nat.succ_pos s)
    have hratio : ((j - s : ℕ) : ℝ) * q ≤ ((s + 1 : ℕ) : ℝ) * (1 - q) := by
      dsimp [q]
      rw [Nat.cast_sub (le_of_lt hsj)]
      have hmul : ((j : ℝ) - (s : ℝ)) * (k : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((j : ℝ) - (k : ℝ)) := by
        have hnat : (j - s) * k ≤ (s + 1) * (j - k) := by
          zify [le_of_lt hkj, le_of_lt hsj]
          have h1' : (k : ℤ) ≤ s := by omega
          have h2' : (s : ℤ) ≤ j := by omega
          nlinarith
        have hcast : (((j - s) * k : ℕ) : ℝ) ≤ (((s + 1) * (j - k) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        simpa [Nat.cast_sub (le_of_lt hkj), Nat.cast_sub (le_of_lt hsj)] using hcast
      have h1' : ((s + 1 : ℕ) : ℝ) * (1 - (k : ℝ) / (j : ℝ)) =
          ((s + 1 : ℕ) : ℝ) * ((j : ℝ) - (k : ℝ)) / (j : ℝ) := by field_simp [ne_of_gt hj_pos]
      have h2' : ((j : ℝ) - (s : ℝ)) * ((k : ℝ) / (j : ℝ)) =
          ((j : ℝ) - (s : ℝ)) * (k : ℝ) / (j : ℝ) := by ring
      rw [h1', h2']
      exact div_le_div_of_nonneg_right hmul (le_of_lt hj_pos)
    have hmul_ch := mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg (Nat.choose j s))
    have hrew1 : ((s + 1 : ℕ) : ℝ) * (1 - q) * (Nat.choose j s : ℝ) =
        ((s + 1 : ℕ) : ℝ) * ((Nat.choose j s : ℝ) * (1 - q)) := by ring
    have hrew2 : ((j - s : ℕ) : ℝ) * q * (Nat.choose j s : ℝ) =
        ((s + 1 : ℕ) : ℝ) * ((Nat.choose j (s + 1) : ℝ) * q) := by
      calc ((j - s : ℕ) : ℝ) * q * (Nat.choose j s : ℝ)
          = (((j - s : ℕ) : ℝ) * (Nat.choose j s : ℝ)) * q := by ring
        _ = (((s + 1 : ℕ) : ℝ) * (Nat.choose j (s + 1) : ℝ)) * q := by rw [← hch]
        _ = ((s + 1 : ℕ) : ℝ) * ((Nat.choose j (s + 1) : ℝ) * q) := by ring
    rw [hrew1, hrew2] at hmul_ch
    exact le_of_mul_le_mul_left hmul_ch hs1_pos
  have hclimb : ∀ d : ℕ, ∀ r : ℕ, r + d = k →
      (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r) ≤
        (Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k) := by
    intro d; induction d with
    | zero => intro r hr; rw [show r = k by omega]
    | succ d ih =>
      intro r hr
      exact le_trans (hstep_up r (by omega)) (ih (r + 1) (by omega))
  have hdesc : ∀ d : ℕ, k + d ≤ j →
      (Nat.choose j (k + d) : ℝ) * q ^ (k + d) * (1 - q) ^ (j - (k + d)) ≤
        (Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k) := by
    intro d; induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      exact le_trans (hstep_dn (k + d) (by omega) (by omega)) (ih (by omega))
  intro r hrj
  rcases le_total r k with hrk | hkr
  · exact hclimb (k - r) r (by omega)
  · simpa [Nat.add_sub_cancel' hkr] using hdesc (r - k) (by omega)

/-- Elementary max-term lower bound: `C(j, k) ≥ (j + 1)⁻¹ * 2^(j * h₂(k / j))` for `0 < k < j`. -/
lemma choose_ge_two_pow_entropy {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    (1 : ℝ) / ((j : ℝ) + 1) * (2 : ℝ) ^ ((j : ℝ) * binEntropy ((k : ℝ) / (j : ℝ))) ≤
      (Nat.choose j k : ℝ) := by
  let q : ℝ := (k : ℝ) / (j : ℝ)
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.2 (by omega)
  have hq0 : 0 < q := div_pos (Nat.cast_pos.2 hk0) hj_pos
  have hq1 : q < 1 := by dsimp [q]; rw [div_lt_one hj_pos]; exact_mod_cast hkj
  have h1mq : 0 < 1 - q := by linarith
  have hmode : (1 : ℝ) / ((j : ℝ) + 1) ≤ (Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k) := by
    have hbinom : ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * q ^
        r * (1 - q) ^ (j - r) = 1 := by
      have h := add_pow q (1 - q) j
      rw [add_sub_cancel, one_pow] at h
      conv_rhs => rw [h]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hle : ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r) ≤
        ((j : ℝ) + 1) * ((Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k)) := by
      calc ∑ r ∈ Finset.range (j + 1), (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r)
          ≤ ∑ _r ∈ Finset.range (j + 1), ((Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k)) :=
            Finset.sum_le_sum fun r hr => binom_term_le_mode hk0 hkj r
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))
        _ = ((j : ℝ) + 1) * ((Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k)) := by
            simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hbinom] at hle
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hpow_eq : q ^ k * (1 - q) ^ (j - k) = (2 : ℝ) ^ (-((j : ℝ) * binEntropy q)) := by
    rw [← Real.rpow_natCast q k, ← Real.rpow_natCast (1 - q) (j - k),
        Real.rpow_def_of_pos hq0, Real.rpow_def_of_pos h1mq,
        Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_add]
    congr 1
    unfold binEntropy log2
    have hlog2ne : Real.log 2 ≠ 0 := ne_of_gt log2_pos_denom
    have hjk : ((j - k : ℕ) : ℝ) = (j : ℝ) * (1 - q) := by
      rw [Nat.cast_sub (le_of_lt hkj)]; dsimp [q]; field_simp [ne_of_gt hj_pos]
    have hk_eq : (k : ℝ) = (j : ℝ) * q := by dsimp [q]; field_simp [ne_of_gt hj_pos]
    rw [hjk, hk_eq]
    field_simp [hlog2ne]
  rw [mul_assoc, hpow_eq] at hmode
  have hpos2 : 0 < (2 : ℝ) ^ ((j : ℝ) * binEntropy q) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hmode (le_of_lt hpos2)
  have hcancel : (2 : ℝ) ^ (-((j : ℝ) * binEntropy q)) *
      (2 : ℝ) ^ ((j : ℝ) * binEntropy q) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), neg_add_cancel, Real.rpow_zero]
  have hrhs : (Nat.choose j k : ℝ) * (2 : ℝ) ^ (-((j : ℝ) * binEntropy q)) *
      (2 : ℝ) ^ ((j : ℝ) * binEntropy q) =
      (Nat.choose j k : ℝ) := by rw [mul_assoc, hcancel, mul_one]
  linarith

/-! ### 4. Asymptotic Converse (`limsup log2(M_L(n,e))/n ≤ optListCapacity L e`) -/

lemma tendsto_log2_const_mul_n_div_n {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => log2 (c * ((n : ℝ) + 1)) / (n : ℝ)) Filter.atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (show Filter.Tendsto (fun n : ℕ => -(1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) from by
      simpa using (tendsto_const_nhds (x := -(1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    (show Filter.Tendsto (fun n : ℕ => (2 * Real.sqrt (2 * c) / Real.log 2) / Real.sqrt (n : ℝ))
        Filter.atTop (nhds 0) from by
      refine tendsto_const_nhds.div_atTop ?_
      rw [Filter.tendsto_atTop_atTop]
      intro b
      refine ⟨Nat.ceil ((max b 0) ^ 2), fun n hn => ?_⟩
      have hle : (max b 0) ^ 2 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
      exact le_trans (le_max_left b 0) (Real.le_sqrt_of_sq_le hle)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil (1 / c)))] with n hn
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
    have hnc : 1 / c ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hge1 : 1 ≤ c * ((n : ℝ) + 1) := by
      have : 1 ≤ c * (n : ℝ) := by rwa [div_le_iff₀ hc, mul_comm] at hnc
      nlinarith
    have hlog_nn : 0 ≤ log2 (c * ((n : ℝ) + 1)) / (n : ℝ) :=
      div_nonneg (div_nonneg (Real.log_nonneg hge1) (le_of_lt log2_pos_denom)) (le_of_lt hn_pos)
    have hneg : -(1 : ℝ) / (n : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (by norm_num) (le_of_lt hn_pos)
    linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hsn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have harg_le : c * ((n : ℝ) + 1) ≤ (2 * c) * (n : ℝ) := by nlinarith
    have hlog_le : Real.log (c * ((n : ℝ) + 1)) ≤ 2 * Real.sqrt ((2 * c) * (n : ℝ)) := by
      have h1 : Real.log (c * ((n : ℝ) + 1)) ≤ Real.log ((2 * c) * (n : ℝ)) :=
        Real.log_le_log (by positivity) harg_le
      have h2 : Real.log ((2 * c) * (n : ℝ)) = 2 * Real.log (Real.sqrt ((2 * c) * (n : ℝ))) := by
        rw [Real.log_sqrt (by positivity)]; ring
      have h3 : Real.log (Real.sqrt ((2 * c) * (n : ℝ))) ≤ Real.sqrt ((2 * c) * (n : ℝ)) :=
        le_trans (Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by positivity))) (by linarith)
      linarith
    unfold log2
    rw [Real.sqrt_mul (by positivity)] at hlog_le
    have hstep : Real.log (c * ((n : ℝ) + 1)) / Real.log 2 / (n : ℝ) ≤
        (2 * (Real.sqrt (2 * c) * Real.sqrt (n : ℝ))) / Real.log 2 / (n : ℝ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hlog_le
          (le_of_lt log2_pos_denom)) (le_of_lt hn_pos)
    refine le_trans hstep (le_of_eq ?_)
    have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
    field_simp [ne_of_gt hsn_pos, ne_of_gt hn_pos, ne_of_gt log2_pos_denom]
    nlinarith [hsq]

/-- Single-`t` asymptotic converse for any `t ∈ [0, e]`. -/
lemma list_capacity_converse_at_t {L : ℕ} (hL : 1 ≤ L) {e t ε : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) (ht0 : 0 ≤ t) (hte : t ≤ e) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      log2 (maxListCodeSize L n e : ℝ) / (n : ℝ) ≤
        ((optRadius L - e) / (optRadius L - t)) * (1 - binEntropy t) + ε := by
  have hρ_pos : 0 < optRadius L := optRadius_pos hL
  have hρ_lt : optRadius L < 1 / 2 := optRadius_lt_half L
  have hW_ge3 : 3 ≤ totalWeight L := by
    unfold totalWeight
    have : 2 ^ 2 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hW1_pos : (0 : ℝ) < (totalWeight L - 1 : ℕ) := Nat.cast_pos.2 (by omega)
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.2 (by omega)
  -- Case split: `t = e` vs `0 ≤ t < e`
  by_cases hte_eq : t = e
  · subst t
    -- Case `t = e`: apply `admissibleListCode_full_hamming` with `j = n, a = ⌊e n⌋`
    have hcoeff1 : (optRadius L - e) / (optRadius L - e) = 1 := div_self (by linarith)
    rw [hcoeff1, one_mul]
    let a : ℕ → ℕ := fun n => Nat.floor (e * (n : ℝ))
    have ha_div : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds e) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (show Filter.Tendsto (fun n : ℕ => e - 1 / (n : ℝ)) Filter.atTop (nhds e) from by
          simpa using (tendsto_const_nhds (x := e)).sub
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
        tendsto_const_nhds ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
        have hlt := Nat.lt_floor_add_one (e * (n : ℝ))
        have : e - 1 / (n : ℝ) = (e * (n : ℝ) - 1) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
        rw [this, div_le_div_iff_of_pos_right hn_pos]; linarith
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
        have hle := Nat.floor_le (by positivity : 0 ≤ e * (n : ℝ))
        rw [div_le_iff₀ hn_pos]; linarith
    have hcont_h2 : ContinuousAt binEntropy e :=
      continuousOn_binEntropy.continuousAt (Icc_mem_nhds he0 (by linarith))
    have hev_h2 : ∀ᶠ n : ℕ in Filter.atTop, binEntropy e - ε / 2 ≤
        binEntropy ((a n : ℝ) / (n : ℝ)) :=
      (hcont_h2.tendsto.comp ha_div).eventually (Ici_mem_nhds
          (by linarith : binEntropy e - ε / 2 < binEntropy e))
    have hev_a_pos : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ a n := by
      have ha_atTop : Filter.Tendsto (fun n : ℕ => (a n : ℝ)) Filter.atTop Filter.atTop := by
        have hmul := Filter.Tendsto.pos_mul_atTop he0 ha_div tendsto_natCast_atTop_atTop
        refine hmul.congr' ?_
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))
      filter_upwards [ha_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
      exact_mod_cast hn
    have hev_a_lt : ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) / (n : ℝ) < 1 / 2 :=
      ha_div.eventually (gt_mem_nhds (lt_trans heρ hρ_lt))
    have hev_pref : ∀ᶠ n : ℕ in Filter.atTop, log2 ((L : ℝ) * ((n : ℝ) + 1)) / (n : ℝ) ≤ ε / 2 :=
      (tendsto_log2_const_mul_n_div_n hL_pos).eventually (Iic_mem_nhds
          (by linarith : (0 : ℝ) < ε / 2))
    filter_upwards [Filter.eventually_ge_atTop 1, hev_h2, hev_a_pos, hev_a_lt, hev_pref] with
      n hn1 hh2 ha1 halt hpref
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have ha_lt_n : a n < n := by
      have : (a n : ℝ) < (n : ℝ) := by
        have := (div_lt_iff₀ hn_pos).mp halt; linarith
      exact Nat.cast_lt.mp this
    have hm_pos : (0 : ℝ) < maxListCodeSize L n e := by
      have : L ≤ maxListCodeSize L n e :=
        le_maxListCodeSize (le_of_lt he0) (admissibleListCode_of_le L n e le_rfl)
      have : 0 < maxListCodeSize L n e := by omega
      exact Nat.cast_pos.2 this
    have ha_floor : ((a n : ℕ) : ℤ) ≤ ⌊e * (n : ℝ)⌋ := by
      have h1 : (a n : ℝ) ≤ e * (n : ℝ) := Nat.floor_le (by positivity)
      exact Int.le_floor.mpr (by exact_mod_cast h1)
    have hham := admissibleListCode_full_hamming (maxListCodeSize_admissible (L :=
        L) (n := n) (le_of_lt he0)) ha_floor
    have hch_le_sum : Nat.choose n (a n) ≤ ∑ v ∈ Finset.range (a n + 1), Nat.choose n v :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))
    have hm_ch : (maxListCodeSize L n e : ℝ) * (Nat.choose n (a n) :
        ℝ) ≤ (L : ℝ) * (2 : ℝ) ^ n := by
      have hnat : maxListCodeSize L n e * Nat.choose n (a n) ≤ L * 2 ^ n :=
        le_trans (Nat.mul_le_mul_left _ hch_le_sum) hham
      exact_mod_cast hnat
    have hch_lb := choose_ge_two_pow_entropy ha1 ha_lt_n
    have hprod_lb : (maxListCodeSize L n e : ℝ) *
        ((1 : ℝ) / ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * binEntropy ((a n : ℝ) / (n : ℝ)))) ≤
        (L : ℝ) * (2 : ℝ) ^ n :=
      le_trans (mul_le_mul_of_nonneg_left hch_lb (le_of_lt hm_pos)) hm_ch
    have hm_ub : (maxListCodeSize L n e : ℝ) ≤
        (L : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ ((n : ℝ) * (1 - binEntropy ((a n : ℝ) / (n : ℝ)))) := by
      have hpow_pos : 0 < (2 : ℝ) ^ ((n : ℝ) * binEntropy ((a n : ℝ) / (n : ℝ))) :=
        Real.rpow_pos_of_pos (by norm_num) _
      have hpow_sub : (2 : ℝ) ^ ((n : ℝ) * (1 - binEntropy ((a n : ℝ) / (n : ℝ)))) =
          (2 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℝ) * binEntropy ((a n : ℝ) / (n : ℝ))) := by
        rw [← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring
      rw [hpow_sub]
      have h1 := mul_le_mul_of_nonneg_right hprod_lb (by positivity : 0 ≤
          ((n : ℝ) + 1) / (2 : ℝ) ^ ((n : ℝ) * binEntropy ((a n : ℝ) / (n : ℝ))))
      have hl : (maxListCodeSize L n e : ℝ) * ((1 : ℝ) / ((n : ℝ) + 1) *
          (2 : ℝ) ^ ((n : ℝ) * binEntropy ((a n : ℝ) / (n : ℝ)))) *
          (((n : ℝ) + 1) / (2 : ℝ) ^ ((n : ℝ) * binEntropy ((a n : ℝ) /
              (n : ℝ)))) = (maxListCodeSize L n e : ℝ) := by
        field_simp [ne_of_gt hpow_pos, (by linarith : (n : ℝ) + 1 ≠ 0)]
      have hr : (L : ℝ) * (2 : ℝ) ^ n * (((n : ℝ) + 1) / (2 : ℝ) ^ ((n : ℝ) *
          binEntropy ((a n : ℝ) / (n : ℝ)))) =
          (L : ℝ) * ((n : ℝ) + 1) * ((2 : ℝ) ^ n / (2 : ℝ) ^ ((n : ℝ) *
              binEntropy ((a n : ℝ) / (n : ℝ)))) := by ring
      linarith
    have hlog := log2_le_log2 hm_pos hm_ub
    rw [log2_mul (by positivity) (by positivity), log2_two_rpow] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hn_pos)
    rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
    linarith
  · have hte_lt : t < e := lt_of_le_of_ne hte hte_eq
    -- Case `0 ≤ t < e`: pick `α' ∈ (α, 1)` close enough that `(α' - α) * (1 - h₂(t)) < ε / 3`
    let α : ℝ := (optRadius L - e) / (optRadius L - t)
    have hρmt : 0 < optRadius L - t := by linarith
    have hα_pos : 0 < α := div_pos (by linarith) hρmt
    have hα_lt1 : α < 1 := by dsimp [α]; rw [div_lt_one hρmt]; linarith
    let δα : ℝ := min ((1 - α) / 2) (ε / 4)
    have hδα_pos : 0 < δα := lt_min (half_pos (by linarith)) (by positivity)
    let α' : ℝ := α + δα
    have hα'_gt : α < α' := by dsimp [α']; linarith
    have hα'_lt1 : α' < 1 := by dsimp [α', δα]; linarith [min_le_left ((1 - α) / 2) (ε / 4)]
    have hα'_pos : 0 < α' := lt_trans hα_pos hα'_gt
    -- Strict margin: `t * α' + ρ * (1 - α') < e`
    have hstrict : t * α' + optRadius L * (1 - α') < e := by
      have hAt : t * α + optRadius L * (1 - α) = e := by
        dsimp [α]; field_simp [ne_of_gt hρmt]; ring
      nlinarith
    let slack : ℝ := e - (t * α' + optRadius L * (1 - α'))
    have hslack_pos : 0 < slack := by dsimp [slack]; linarith
    let j : ℕ → ℕ := fun n => Nat.ceil (α' * (n : ℝ))
    let a : ℕ → ℕ := fun n => Nat.floor (t * (j n : ℝ))
    have hj_div : Filter.Tendsto (fun n : ℕ => (j n : ℝ) / (n : ℝ)) Filter.atTop (nhds α') := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds
        (show Filter.Tendsto (fun n : ℕ => α' + 1 / (n : ℝ)) Filter.atTop (nhds α') from by
          simpa using (tendsto_const_nhds (x := α')).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
        rw [le_div_iff₀ hn_pos]; exact Nat.le_ceil _
      · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
        have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ α' * (n : ℝ))
        have : α' + 1 / (n : ℝ) = (α' * (n : ℝ) + 1) / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
        rw [this, div_le_div_iff_of_pos_right hn_pos]; linarith
    have hj_atTop : Filter.Tendsto (fun n : ℕ => (j n : ℝ)) Filter.atTop Filter.atTop := by
      have hmul := Filter.Tendsto.pos_mul_atTop hα'_pos hj_div tendsto_natCast_atTop_atTop
      refine hmul.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (by omega))
    -- Eventually `j n ≤ n` and `a n + ⌈ρ (n - j n)⌉ ≤ ⌊e n⌋`
    have hev_jn : ∀ᶠ n : ℕ in Filter.atTop, j n ≤ n := by
      filter_upwards [Filter.eventually_ge_atTop 1,
          hj_div.eventually (gt_mem_nhds hα'_lt1)] with n hn1 hjlt
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have : (j n : ℝ) < (n : ℝ) := by rwa [div_lt_one hn_pos] at hjlt
      exact Nat.cast_le.mp (le_of_lt this)
    have hev_cond : ∀ᶠ n : ℕ in Filter.atTop,
        (a n : ℤ) + ⌈optRadius L * ((n - j n : ℕ) : ℝ)⌉ ≤ ⌊e * (n : ℝ)⌋ := by
      -- Since `a n ≤ t j n`, `⌈ρ(n-j)⌉ < ρ(n-j) + 1`, `⌊e n⌋ > e n - 1`, it suffices `t j + ρ(n-j)
      -- + 2 ≤ e n`
      have hev_lin : ∀ᶠ n : ℕ in Filter.atTop,
          (t - optRadius L) * ((j n : ℝ) / (n : ℝ)) + optRadius L + 2 / (n : ℝ) ≤ e := by
        have htend : Filter.Tendsto (fun n : ℕ =>
            (t - optRadius L) * ((j n : ℝ) / (n : ℝ)) + optRadius L + 2 / (n : ℝ))
            Filter.atTop (nhds (t * α' + optRadius L * (1 - α'))) := by
          have h1 := (((tendsto_const_nhds (x := t - optRadius L)).mul hj_div).add
            (tendsto_const_nhds (x := optRadius L))).add
            ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
          simpa [show (t - optRadius L) * α' + optRadius L + 0 = t * α' +
              optRadius L * (1 - α') by ring] using h1
        exact htend.eventually (Iic_mem_nhds hstrict)
      filter_upwards [Filter.eventually_ge_atTop 1, hev_jn, hev_lin] with n hn1 hjn hlin
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have ha_le : (a n : ℝ) ≤ t * (j n : ℝ) := Nat.floor_le (by positivity)
      have hceil_lt : (⌈optRadius L * ((n - j n : ℕ) : ℝ)⌉ : ℝ) < optRadius L *
          ((n - j n : ℕ) : ℝ) + 1 :=
        Int.ceil_lt_add_one _
      have hsub : ((n - j n : ℕ) : ℝ) = (n : ℝ) - (j n : ℝ) := Nat.cast_sub hjn
      have hmul := mul_le_mul_of_nonneg_right hlin (le_of_lt hn_pos)
      have hrew : ((t - optRadius L) * ((j n : ℝ) / (n : ℝ)) + optRadius L +
          2 / (n : ℝ)) * (n : ℝ) =
          t * (j n : ℝ) + optRadius L * ((n : ℝ) - (j n : ℝ)) + 2 := by
        field_simp [ne_of_gt hn_pos]; ring
      rw [hrew] at hmul
      have hreal : (a n : ℝ) + (⌈optRadius L * ((n - j n : ℕ) : ℝ)⌉ : ℝ) ≤ e * (n : ℝ) := by
        have hceil_lt' : (⌈optRadius L * ((n - j n : ℕ) : ℝ)⌉ : ℝ) <
            optRadius L * ((n : ℝ) - (j n : ℝ)) + 1 := by
          rw [← hsub]; exact hceil_lt
        linarith
      exact Int.le_floor.mpr (by push_cast; exact hreal)
    have hev_pref : ∀ᶠ n : ℕ in Filter.atTop,
        log2 (((totalWeight L - 1 : ℕ) : ℝ) * ((n : ℝ) + 1)) / (n : ℝ) ≤ ε / 4 :=
      (tendsto_log2_const_mul_n_div_n hW1_pos).eventually (Iic_mem_nhds
          (by linarith : (0 : ℝ) < ε / 4))
    -- Handle `t = 0` vs `0 < t`
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · -- `t = 0`: `binEntropy 0 = 0`, `∑_{v ≤ 0} C(j, v) = 1`, so `M ≤ (W-1) * 2^j`
      simp only [binEntropy_zero, sub_zero, mul_one]
      have hev_j_close : ∀ᶠ n : ℕ in Filter.atTop, (j n : ℝ) / (n : ℝ) ≤ α' + ε / 4 :=
        hj_div.eventually (Iic_mem_nhds (by linarith : α' < α' + ε / 4))
      filter_upwards [Filter.eventually_ge_atTop 1, hev_jn, hev_cond, hev_pref, hev_j_close] with
        n hn1 hjn hcond hpref hjc
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hm_pos : (0 : ℝ) < maxListCodeSize L n e := by
        have : L ≤ maxListCodeSize L n e :=
          le_maxListCodeSize (le_of_lt he0) (admissibleListCode_of_le L n e le_rfl)
        exact Nat.cast_pos.2 (by omega)
      have hconv := list_capacity_finite_converse (L := L) (n := n) (j := j n) (a := a n)
        (le_of_lt he0) hjn hcond
      have hsum_ge1 : 1 ≤ ∑ v ∈ Finset.range (a n + 1), Nat.choose (j n) v := by
        have h0 : Nat.choose (j n) 0 ≤ ∑ v ∈ Finset.range (a n + 1), Nat.choose (j n) v :=
          Finset.single_le_sum (f := fun v => Nat.choose (j n) v)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.succ_pos (a n)))
        simpa using h0
      have hm_le : (maxListCodeSize L n e : ℝ) ≤
          ((totalWeight L - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) * (2 : ℝ) ^ (j n) := by
        have hnat : maxListCodeSize L n e ≤ (totalWeight L - 1) * 2 ^ (j n) :=
          le_trans (Nat.le_mul_of_pos_right _ (by omega)) hconv
        have h1 : (maxListCodeSize L n e : ℝ) ≤ ((totalWeight L -
            1 : ℕ) : ℝ) * (2 : ℝ) ^ (j n) := by
          exact_mod_cast hnat
        have hn1' : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j n)]
      have hlog := log2_le_log2 hm_pos hm_le
      rw [log2_mul (by positivity) (by positivity), log2_two_pow] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hn_pos)
      rw [add_div] at hdiv
      have hα'_le : α' ≤ α + ε / 4 := by
        dsimp [α', δα]
        linarith [min_le_right ((1 - α) / 2) (ε / 4)]
      dsimp [α] at hα'_le; rw [sub_zero] at hα'_le
      linarith
    · -- `0 < t < e`: use `choose_ge_two_pow_entropy` at `(j n, a n)`
      have ha_div : Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (j n : ℝ)) Filter.atTop (nhds t) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (show Filter.Tendsto (fun n : ℕ => t - 1 / (j n : ℝ)) Filter.atTop (nhds t) from by
            simpa using (tendsto_const_nhds (x := t)).sub
              ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hj_atTop))
          tendsto_const_nhds ?_ ?_
        · filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
          have hj_pos : (0 : ℝ) < j n := by linarith
          have hlt := Nat.lt_floor_add_one (t * (j n : ℝ))
          have : t - 1 / (j n : ℝ) = (t * (j n : ℝ) - 1) / (j n : ℝ) := by
            field_simp [ne_of_gt hj_pos]
          rw [this, div_le_div_iff_of_pos_right hj_pos]; linarith
        · filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
          have hj_pos : (0 : ℝ) < j n := by linarith
          have hle := Nat.floor_le (by positivity : 0 ≤ t * (j n : ℝ))
          rw [div_le_iff₀ hj_pos]; linarith
      have hcont_h2 : ContinuousAt binEntropy t :=
        continuousOn_binEntropy.continuousAt (Icc_mem_nhds ht_pos (by linarith))
      have hev_main : ∀ᶠ n : ℕ in Filter.atTop,
          ((j n : ℝ) / (n : ℝ)) * (1 - binEntropy ((a n : ℝ) / (j n : ℝ))) ≤
            α' * (1 - binEntropy t) + ε / 4 := by
        have htend : Filter.Tendsto (fun n : ℕ =>
            ((j n : ℝ) / (n : ℝ)) * (1 - binEntropy ((a n : ℝ) / (j n : ℝ))))
            Filter.atTop (nhds (α' * (1 - binEntropy t))) :=
          hj_div.mul (tendsto_const_nhds.sub (hcont_h2.tendsto.comp ha_div))
        exact htend.eventually (Iic_mem_nhds
            (by linarith : α' * (1 - binEntropy t) < α' * (1 - binEntropy t) + ε / 4))
      have hev_a_pos : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ a n := by
        have ha_atTop : Filter.Tendsto (fun n : ℕ => (a n : ℝ)) Filter.atTop Filter.atTop := by
          have hmul := Filter.Tendsto.pos_mul_atTop ht_pos ha_div hj_atTop
          refine hmul.congr' ?_
          filter_upwards [hj_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
          exact div_mul_cancel₀ _ (by linarith)
        filter_upwards [ha_atTop.eventually (Filter.eventually_ge_atTop (1 : ℝ))] with n hn
        exact_mod_cast hn
      have hev_a_lt : ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) / (j n : ℝ) < 1 / 2 :=
        ha_div.eventually (gt_mem_nhds (by linarith))
      have hev_j_pos : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) ≤ (j n : ℝ) :=
        hj_atTop.eventually (Filter.eventually_ge_atTop 1)
      -- Also `0 ≤ binEntropy t ≤ 1` so `1 - binEntropy t ≤ 1`.
      have h1mh2_le1 : 1 - binEntropy t ≤ 1 := by
        have hnn : 0 ≤ binEntropy t := by
          unfold binEntropy log2
          have h1 : Real.log t ≤ 0 := Real.log_nonpos (le_of_lt ht_pos) (by linarith)
          have h2 : Real.log (1 - t) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
          have ht1 : t * (Real.log t / Real.log 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (le_of_lt ht_pos)
                (div_nonpos_of_nonpos_of_nonneg h1 (le_of_lt log2_pos_denom))
          have ht2 : (1 - t) * (Real.log (1 - t) / Real.log 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos
                (by linarith) (div_nonpos_of_nonpos_of_nonneg h2 (le_of_lt log2_pos_denom))
          linarith
        linarith
      filter_upwards [Filter.eventually_ge_atTop 1, hev_jn, hev_cond, hev_pref, hev_main,
        hev_a_pos, hev_a_lt, hev_j_pos] with n hn1 hjn hcond hpref hmain ha1 halt hj1
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
      have hj_pos : (0 : ℝ) < j n := by linarith
      have ha_lt_j : a n < j n := by
        have : (a n : ℝ) < (j n : ℝ) := by
          have := (div_lt_iff₀ hj_pos).mp halt; linarith
        exact Nat.cast_lt.mp this
      have hm_pos : (0 : ℝ) < maxListCodeSize L n e := by
        have : L ≤ maxListCodeSize L n e :=
          le_maxListCodeSize (le_of_lt he0) (admissibleListCode_of_le L n e le_rfl)
        exact Nat.cast_pos.2 (by omega)
      have hconv := list_capacity_finite_converse (L := L) (n := n) (j := j n) (a := a n)
        (le_of_lt he0) hjn hcond
      have hch_le_sum : Nat.choose (j n) (a n) ≤ ∑ v ∈ Finset.range (a n + 1), Nat.choose (j n) v :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))
      have hm_ch : (maxListCodeSize L n e : ℝ) * (Nat.choose (j n) (a n) : ℝ) ≤
          ((totalWeight L - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j n) := by
        have hnat : maxListCodeSize L n e * Nat.choose (j n) (a n) ≤
            (totalWeight L - 1) * 2 ^ (j n) :=
          le_trans (Nat.mul_le_mul_left _ hch_le_sum) hconv
        exact_mod_cast hnat
      have hch_lb := choose_ge_two_pow_entropy ha1 ha_lt_j
      have hprod_lb : (maxListCodeSize L n e : ℝ) *
          ((1 : ℝ) / ((j n : ℝ) + 1) * (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((a n : ℝ) / (j n : ℝ)))) ≤
          ((totalWeight L - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j n) :=
        le_trans (mul_le_mul_of_nonneg_left hch_lb (le_of_lt hm_pos)) hm_ch
      have hj1_le_n1 : (j n : ℝ) + 1 ≤ (n : ℝ) + 1 := by
        have : (j n : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hjn; linarith
      have hm_ub : (maxListCodeSize L n e : ℝ) ≤
          ((totalWeight L - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) *
            (2 : ℝ) ^ ((j n : ℝ) * (1 - binEntropy ((a n : ℝ) / (j n : ℝ)))) := by
        have hpow_pos : 0 < (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((a n : ℝ) / (j n : ℝ))) :=
          Real.rpow_pos_of_pos (by norm_num) _
        have hpow_sub : (2 : ℝ) ^ ((j n : ℝ) * (1 - binEntropy ((a n : ℝ) / (j n : ℝ)))) =
            (2 : ℝ) ^ (j n) / (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((a n : ℝ) / (j n : ℝ))) := by
          rw [← Real.rpow_natCast (2 : ℝ) (j n), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        rw [hpow_sub]
        have h1 := mul_le_mul_of_nonneg_right hprod_lb
          (by positivity : 0 ≤ ((j n : ℝ) + 1) / (2 : ℝ) ^ ((j n : ℝ) *
              binEntropy ((a n : ℝ) / (j n : ℝ))))
        have hl : (maxListCodeSize L n e : ℝ) *
            ((1 : ℝ) / ((j n : ℝ) + 1) * (2 : ℝ) ^ ((j n : ℝ) *
                binEntropy ((a n : ℝ) / (j n : ℝ)))) *
            (((j n : ℝ) + 1) / (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((a n : ℝ) / (j n : ℝ)))) =
            (maxListCodeSize L n e : ℝ) := by
          field_simp [ne_of_gt hpow_pos, (by linarith : (j n : ℝ) + 1 ≠ 0)]
        have hr_le : ((totalWeight L - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j n) *
            (((j n : ℝ) + 1) / (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((a n : ℝ) / (j n : ℝ)))) ≤
            ((totalWeight L - 1 : ℕ) : ℝ) * ((n : ℝ) + 1) *
            ((2 : ℝ) ^ (j n) / (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((a n : ℝ) / (j n : ℝ)))) := by
          have : ((totalWeight L - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (j n) *
              (((j n : ℝ) + 1) / (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((a n : ℝ) / (j n : ℝ)))) =
              ((totalWeight L - 1 : ℕ) : ℝ) * ((j n : ℝ) + 1) *
              ((2 : ℝ) ^ (j n) / (2 : ℝ) ^ ((j n : ℝ) * binEntropy ((a n : ℝ) /
                  (j n : ℝ)))) := by ring
          rw [this]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj1_le_n1 (le_of_lt hW1_pos))
              (by positivity)
        linarith
      have hlog := log2_le_log2 hm_pos hm_ub
      rw [log2_mul (by positivity) (by positivity), log2_two_rpow] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog (le_of_lt hn_pos)
      rw [add_div, mul_div_right_comm] at hdiv
      have hα'_le : α' ≤ α + ε / 4 := by
        dsimp [α', δα]
        linarith [min_le_right ((1 - α) / 2) (ε / 4)]
      have hterm_diff : α' * (1 - binEntropy t) ≤ α * (1 - binEntropy t) + ε / 4 := by
        have hδα_le : δα ≤ ε / 4 := min_le_right _ _
        have h1m_nn : 0 ≤ 1 - binEntropy t := by
          -- Even simpler: `binEntropy t ≤ 1` follows from `t * log2 t + (1-t) * log2(1-t) ≥ -1` via
          -- Jensen or `log(x) ≤ x-1`
          have hlog_inv : -(binEntropy t) ≥ -1 := by
            unfold binEntropy log2
            have h1mt : 0 < 1 - t := by linarith
            have h1 : t * Real.log (1 / (2 * t)) ≤ t * (1 / (2 * t) - 1) :=
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
                  (by positivity)) (le_of_lt ht_pos)
            have h2 : (1 - t) * Real.log (1 / (2 * (1 - t))) ≤ (1 - t) * (1 / (2 * (1 - t)) - 1) :=
              mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) (le_of_lt h1mt)
            have hc1 : t * (1 / (2 * t) - 1) = 1 / 2 - t := by field_simp [ne_of_gt ht_pos]
            have hc2 : (1 - t) * (1 / (2 * (1 - t)) - 1) = t - 1 / 2 := by
              field_simp [ne_of_gt h1mt]; ring
            have hl1 : Real.log (1 / (2 * t)) = -Real.log 2 - Real.log t := by
              rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt ht_pos)]; ring
            have hl2 : Real.log (1 / (2 * (1 - t))) = -Real.log 2 - Real.log (1 - t) := by
              rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt h1mt)]; ring
            rw [hl1, hc1] at h1; rw [hl2, hc2] at h2
            have hsum : -(t * Real.log t + (1 - t) * Real.log (1 - t)) ≤ Real.log 2 := by linarith
            have hdiv1 := div_le_div_of_nonneg_right hsum (le_of_lt log2_pos_denom)
            rw [div_self (ne_of_gt log2_pos_denom), neg_div] at hdiv1
            have hrew : (t * (Real.log t / Real.log 2) + (1 - t) *
                (Real.log (1 - t) / Real.log 2)) =
                (t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2 := by ring
            rw [hrew]; linarith
          linarith
        dsimp [α']; nlinarith
      linarith

/-- **Full Asymptotic Converse (Section 2 of G4L-CAPACITY):**
For every `L ≥ 1`, `0 < e < ρ_L`, and `ε > 0`, eventually for all large `n`,
`log2 (maxListCodeSize L n e : ℝ) / n ≤ optListCapacity L e + ε`. -/
theorem list_capacity_converse {L : ℕ} (hL : 1 ≤ L) {e ε : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      log2 (maxListCodeSize L n e : ℝ) / (n : ℝ) ≤ optListCapacity L e + ε := by
  have hne : ({ val : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) e,
      val = ((optRadius L - e) / (optRadius L - t)) * (1 - binEntropy t) }).Nonempty :=
    ⟨((optRadius L - e) / (optRadius L - e)) * (1 - binEntropy e), e, ⟨le_of_lt he0, le_rfl⟩, rfl⟩
  obtain ⟨val, ⟨t, ht, rfl⟩, hval_lt⟩ := exists_lt_of_csInf_lt hne
      (by linarith : optListCapacity L e < optListCapacity L e + ε / 2)
  filter_upwards [list_capacity_converse_at_t hL he0 heρ ht.1 ht.2 (half_pos hε)] with n hn
  linarith

/-! ### 5. Section 6 Exact Duality & Piecewise Formula (Eqs. (1), (2), (14)) -/

/-- Equation (14): For `0 < z < 1/2`, with `λ_z = (1/2) ln((1-z)/z)`:
`(1 - h₂(z)) ln 2 = (1 - 2 z) λ_z - ln(cosh λ_z)`, and for every `λ > 0`,
`(1 - 2 z) λ - ln(cosh λ) ≤ (1 - h₂(z)) ln 2`. -/
lemma fenchel_binEntropy_eq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 2) :
    let lam_z : ℝ := (1 / 2) * Real.log ((1 - z) / z)
    0 < lam_z ∧
    (1 - 2 * z) * lam_z - Real.log (Real.cosh lam_z) = (1 - binEntropy z) * Real.log 2 := by
  intro lam_z
  have h1mz : 0 < 1 - z := by linarith
  have hgt1 : 1 < (1 - z) / z := by rw [one_lt_div hz0]; linarith
  have hlam_pos : 0 < lam_z := mul_pos (by norm_num) (Real.log_pos hgt1)
  refine ⟨hlam_pos, ?_⟩
  have hexp_p : Real.exp lam_z = Real.sqrt ((1 - z) / z) := by
    dsimp [lam_z]; rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos h1mz hz0), mul_comm]
  have hexp_m : Real.exp (-lam_z) = Real.sqrt (z / (1 - z)) := by
    rw [Real.exp_neg, hexp_p, ← Real.sqrt_inv, inv_div]
  have hcosh : Real.cosh lam_z = 1 / (2 * Real.sqrt (z * (1 - z))) := by
    rw [Real.cosh_eq, hexp_p, hexp_m,
        Real.sqrt_div (le_of_lt h1mz), Real.sqrt_div (le_of_lt hz0), Real.sqrt_mul (le_of_lt hz0)]
    have hsz : 0 < Real.sqrt z := Real.sqrt_pos.2 hz0
    have hs1 : 0 < Real.sqrt (1 - z) := Real.sqrt_pos.2 h1mz
    field_simp [ne_of_gt hsz, ne_of_gt hs1]
    rw [Real.sq_sqrt (le_of_lt h1mz), Real.sq_sqrt (le_of_lt hz0)]; ring
  have hlog_ch : Real.log (Real.cosh lam_z) =
      -Real.log 2 - (1 / 2) * (Real.log z + Real.log (1 - z)) := by
    rw [hcosh, one_div, Real.log_inv, Real.log_mul
        (by norm_num) (ne_of_gt (Real.sqrt_pos.2 (mul_pos hz0 h1mz))),
        Real.log_sqrt (le_of_lt (mul_pos hz0 h1mz)), Real.log_mul (ne_of_gt hz0) (ne_of_gt h1mz)]
    ring
  rw [hlog_ch]
  unfold binEntropy log2
  dsimp [lam_z]
  rw [Real.log_div (ne_of_gt h1mz) (ne_of_gt hz0)]
  field_simp [ne_of_gt log2_pos_denom]
  ring

/-- Universal dual upper bound for `0 ≤ z < 1/2` and every `λ > 0`:
`(1 - 2 z) λ - ln(cosh λ) ≤ (1 - h₂(z)) ln 2`. -/
lemma dual_term_le_binEntropy {z lam : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1 / 2) (_hlam : 0 < lam) :
    (1 - 2 * z) * lam - Real.log (Real.cosh lam) ≤ (1 - binEntropy z) * Real.log 2 := by
  have h1mz : 0 < 1 - z := by linarith
  -- Use `e^λ / (2 cosh λ) = 1 / (1 + e^(-2λ))` and `KL(z ‖ q) ≥ 0` where `q = e^(-λ) / (2 cosh λ)`.
  let q : ℝ := Real.exp (-lam) / (2 * Real.cosh lam)
  have h2ch : 0 < 2 * Real.cosh lam := by linarith [Real.cosh_pos lam]
  have hq_pos : 0 < q := div_pos (Real.exp_pos _) h2ch
  have h1mq_eq : 1 - q = Real.exp lam / (2 * Real.cosh lam) := by
    dsimp [q]
    rw [Real.cosh_eq]
    have hden : 0 < Real.exp lam + Real.exp (-lam) := by positivity
    field_simp [hden.ne']
    ring
  have h1mq_pos : 0 < 1 - q := by rw [h1mq_eq]; exact div_pos (Real.exp_pos _) h2ch
  have hlogq : Real.log q = -lam - Real.log 2 - Real.log (Real.cosh lam) := by
    dsimp [q]
    rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h2ch), Real.log_exp,
        Real.log_mul (by norm_num) (ne_of_gt (Real.cosh_pos lam))]; ring
  have hlog1q : Real.log (1 - q) = lam - Real.log 2 - Real.log (Real.cosh lam) := by
    rw [h1mq_eq, Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt h2ch), Real.log_exp,
        Real.log_mul (by norm_num) (ne_of_gt (Real.cosh_pos lam))]; ring
  -- `z log(q/z) + (1-z) log((1-q)/(1-z)) ≤ 0` via `log u ≤ u - 1`
  have hkl_nn : 0 ≤ z * Real.log z + (1 - z) * Real.log (1 - z) - (z *
      Real.log q + (1 - z) * Real.log (1 - q)) := by
    have h2 : (1 - z) * Real.log ((1 - q) / (1 - z)) ≤ (1 - q) - (1 - z) := by
      have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
          (div_pos h1mq_pos h1mz)) (le_of_lt h1mz)
      have hc : (1 - z) * ((1 - q) / (1 - z) - 1) = (1 - q) - (1 - z) := by
        field_simp [ne_of_gt h1mz]
      linarith
    rw [Real.log_div (ne_of_gt h1mq_pos) (ne_of_gt h1mz)] at h2
    rcases eq_or_lt_of_le hz0 with rfl | hz_pos
    · simp only [zero_mul, sub_zero, zero_add] at h2 ⊢; linarith
    · have h1 : z * Real.log (q / z) ≤ q - z := by
        have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
            (div_pos hq_pos hz_pos)) (le_of_lt hz_pos)
        have hc : z * (q / z - 1) = q - z := by field_simp [ne_of_gt hz_pos]
        linarith
      rw [Real.log_div (ne_of_gt hq_pos) (ne_of_gt hz_pos)] at h1
      linarith
  rw [hlogq, hlog1q] at hkl_nn
  unfold binEntropy log2
  have hrew : (1 - -(z * (Real.log z / Real.log 2) + (1 - z) * (Real.log (1 -
      z) / Real.log 2))) * Real.log 2 =
      Real.log 2 + z * Real.log z + (1 - z) * Real.log (1 - z) := by
    field_simp [ne_of_gt log2_pos_denom]; ring
  rw [hrew]; linarith

/-- Key strict monotonicity of `λ ↦ ln(cosh λ) / λ` on `(0, ∞)`. -/
lemma strictMonoOn_logCosh_div :
    StrictMonoOn (fun lam : ℝ => Real.log (Real.cosh lam) / lam) (Set.Ioi 0) := by
  -- Derivative is `(lam * tanh lam - log (cosh lam)) / lam^2 > 0`
  have hnum_pos : ∀ lam : ℝ, 0 < lam → 0 < lam * Real.tanh lam - Real.log (Real.cosh lam) := by
    intro lam hlam
    let f : ℝ → ℝ := fun u => u * Real.tanh u - Real.log (Real.cosh u)
    have hf0 : f 0 = 0 := by simp [f]
    have hderiv : ∀ u : ℝ, HasDerivAt f (u / (Real.cosh u) ^ 2) u := by
      intro u
      have htanh : HasDerivAt Real.tanh ((Real.cosh u) ^ 2)⁻¹ u := by
        have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (ne_of_gt (Real.cosh_pos u))
        have hfun : (Real.sinh / Real.cosh) = Real.tanh := by
          ext t; exact (Real.tanh_eq_sinh_div_cosh t).symm
        rw [hfun] at h
        refine h.congr_deriv ?_
        have hch : Real.cosh u ≠ 0 := ne_of_gt (Real.cosh_pos u)
        have hid := Real.cosh_sq_sub_sinh_sq u
        field_simp [hch]
        nlinarith [hid]
      have hmul : HasDerivAt (fun t => t * Real.tanh t)
          (1 * Real.tanh u + u * ((Real.cosh u) ^ 2)⁻¹) u := (hasDerivAt_id' u).fun_mul htanh
      have hlog : HasDerivAt (fun t => Real.log (Real.cosh t))
          (Real.sinh u / Real.cosh u) u := (Real.hasDerivAt_cosh u).log (ne_of_gt (Real.cosh_pos u))
      refine (hmul.fun_sub hlog).congr_deriv ?_
      rw [Real.tanh_eq_sinh_div_cosh]; ring
    have hcont : ContinuousOn f (Set.Icc 0 lam) :=
        fun u _ => (hderiv u).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f _ hlam hcont (fun u _ => hderiv u)
    have hc_pos : 0 < c / (Real.cosh c) ^ 2 := div_pos hc.1 (pow_pos (Real.cosh_pos c) 2)
    rw [hf0, sub_zero, sub_zero, eq_div_iff (ne_of_gt hlam)] at hceq
    have : 0 < f lam := by nlinarith
    exact this
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro lam hlam
    exact ((Real.continuous_cosh.log fun u => ne_of_gt (Real.cosh_pos u)).continuousAt.div
      continuousAt_id (ne_of_gt (Set.mem_Ioi.mp hlam))).continuousWithinAt
  · intro lam hlam
    rw [interior_Ioi] at hlam
    have hlam_pos : 0 < lam := Set.mem_Ioi.mp hlam
    have hlog : HasDerivAt (fun t => Real.log (Real.cosh t)) (Real.sinh lam / Real.cosh lam) lam :=
      (Real.hasDerivAt_cosh lam).log (ne_of_gt (Real.cosh_pos lam))
    have hq := hlog.fun_div (hasDerivAt_id' lam) (ne_of_gt hlam_pos)
    rw [hq.deriv]
    have hrew : (Real.sinh lam / Real.cosh lam * lam - Real.log (Real.cosh lam) * 1) / lam ^ 2 =
        (lam * Real.tanh lam - Real.log (Real.cosh lam)) / lam ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh]; ring
    rw [hrew]
    exact div_pos (hnum_pos lam hlam_pos) (pow_pos hlam_pos 2)

/-- Existence of a positive root `λ_* > 0` of `ln(cosh λ_*) = λ_* / W`,
together with `t_* = (1 + exp(2 λ_*))⁻¹ ∈ (0, ρ_L)`. See `existsUnique_lamStar`. -/
lemma exists_unique_lamStar {L : ℕ} (hL : 1 ≤ L) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      Real.log (Real.cosh lamStar) = lamStar / (totalWeight L : ℝ) ∧
      0 < (1 + Real.exp (2 * lamStar))⁻¹ ∧
      (1 + Real.exp (2 * lamStar))⁻¹ < optRadius L := by
  have hW_ge3 : 3 ≤ totalWeight L := by
    unfold totalWeight
    have : 2 ^ 2 ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hW_pos : (0 : ℝ) < (totalWeight L : ℝ) := Nat.cast_pos.2 (by omega)
  let δ : ℝ := 1 / (totalWeight L : ℝ)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ < 1 := by
    dsimp [δ]; rw [div_lt_one hW_pos]; exact_mod_cast (show 1 < totalWeight L by omega)
  let g : ℝ → ℝ := fun lam => Real.log (Real.cosh lam) / lam
  -- Show `g(δ) < δ` (since `ln cosh u ≤ u² / 2`) and `g(U) > δ` for `U = (ln 2 + 1) / (1 - δ)`
  have hlog_cosh_le : ∀ u : ℝ, 0 ≤ u → Real.log (Real.cosh u) ≤ u ^ 2 / 2 := by
    intro u hu
    have hch : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
      let φ : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * Real.cosh t
      have hphi : AntitoneOn φ (Set.Ici 0) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
        · exact ((Real.continuous_exp.comp
              ((continuous_pow 2).div_const 2).neg).mul Real.continuous_cosh).continuousOn
        · intro t _
          have hd1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t :=
            (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by norm_num)
          exact ((hd1.exp.fun_mul (Real.hasDerivAt_cosh t))).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht0 : 0 ≤ t := le_of_lt ht
          have hd1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-t) t :=
            (((hasDerivAt_pow 2 t).div_const 2).neg).congr_deriv (by norm_num)
          have hφ := hd1.exp.fun_mul (Real.hasDerivAt_cosh t)
          rw [hφ.deriv]
          -- `sinh t ≤ t * cosh t` for `t ≥ 0`
          have hst : Real.sinh t ≤ t * Real.cosh t := by
            let ψ : ℝ → ℝ := fun s => s * Real.cosh s - Real.sinh s
            have hψ : MonotoneOn ψ (Set.Ici 0) := by
              refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
              · exact ((continuous_id.mul Real.continuous_cosh).sub
                    Real.continuous_sinh).continuousOn
              · intro s _
                exact (((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub
                  (Real.hasDerivAt_sinh s)).differentiableAt.differentiableWithinAt
              · intro s hs
                rw [interior_Ici] at hs
                have h := ((hasDerivAt_id' s).fun_mul (Real.hasDerivAt_cosh s)).fun_sub
                    (Real.hasDerivAt_sinh s)
                rw [h.deriv]
                have hsh : 0 ≤ Real.sinh s := by
                  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -s ≤
                      s by linarith [Set.mem_Ioi.mp hs])]
                nlinarith [Set.mem_Ioi.mp hs]
            have hle := hψ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht0) ht0
            simp [ψ] at hle; linarith
          nlinarith [Real.exp_pos (-(t ^ 2 / 2))]
      have hle := hphi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
      simp only [φ, zero_pow
          (by norm_num : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, Real.cosh_zero, mul_one] at hle
      have hprod : Real.exp (-(u ^ 2 / 2)) * Real.exp (u ^ 2 / 2) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (u ^ 2 / 2)))
      calc Real.cosh u = (Real.exp (-(u ^ 2 / 2)) * Real.exp (u ^ 2 / 2)) * Real.cosh u := by
              rw [hprod, one_mul]
        _ = (Real.exp (-(u ^ 2 / 2)) * Real.cosh u) * Real.exp (u ^ 2 / 2) := by ring
        _ ≤ 1 * Real.exp (u ^ 2 / 2) := hmul
        _ = Real.exp (u ^ 2 / 2) := one_mul _
    calc Real.log (Real.cosh u) ≤ Real.log (Real.exp (u ^ 2 / 2)) :=
        Real.log_le_log (Real.cosh_pos u) hch
      _ = u ^ 2 / 2 := Real.log_exp _
  have hg_lo : g δ ≤ δ := by
    dsimp [g]
    calc Real.log (Real.cosh δ) / δ ≤ (δ ^ 2 / 2) / δ :=
          div_le_div_of_nonneg_right (hlog_cosh_le δ (le_of_lt hδ0)) (le_of_lt hδ0)
      _ = δ / 2 := by field_simp [ne_of_gt hδ0]
      _ ≤ δ := by linarith
  let U : ℝ := max (δ + 1) ((Real.log 2 + 1) / (1 - δ))
  have hδU : δ ≤ U := le_trans (by linarith) (le_max_left _ _)
  have hU_pos : 0 < U := lt_of_lt_of_le hδ0 hδU
  have hg_hi : δ ≤ g U := by
    dsimp [g]
    have hch_ge : Real.exp U / 2 ≤ Real.cosh U := by
      rw [Real.cosh_eq]; linarith [Real.exp_pos (-U)]
    have hlog_ge : U - Real.log 2 ≤ Real.log (Real.cosh U) := by
      have h := Real.log_le_log (by positivity) hch_ge
      rwa [Real.log_div (ne_of_gt (Real.exp_pos U)) (by norm_num), Real.log_exp] at h
    have hU_ge : (Real.log 2 + 1) / (1 - δ) ≤ U := le_max_right _ _
    have h1mδ : 0 < 1 - δ := by linarith
    have hmul : Real.log 2 + 1 ≤ U * (1 - δ) := by rwa [div_le_iff₀ h1mδ] at hU_ge
    rw [le_div_iff₀ hU_pos]
    linarith
  have hcont_g : ContinuousOn g (Set.Icc δ U) := fun u hu =>
    ((Real.continuous_cosh.log fun t => ne_of_gt (Real.cosh_pos t)).continuousAt.div
      continuousAt_id (ne_of_gt (lt_of_lt_of_le hδ0 hu.1))).continuousWithinAt
  obtain ⟨lamStar, hmem, hgeq⟩ := intermediate_value_Icc hδU hcont_g ⟨hg_lo, hg_hi⟩
  have hlam_pos : 0 < lamStar := lt_of_lt_of_le hδ0 hmem.1
  have heq : Real.log (Real.cosh lamStar) = lamStar / (totalWeight L : ℝ) := by
    dsimp [g, δ] at hgeq
    have h1 := (div_eq_iff (ne_of_gt hlam_pos)).mp hgeq
    rw [h1]; ring
  let tStar : ℝ := (1 + Real.exp (2 * lamStar))⁻¹
  have htStar_pos : 0 < tStar := inv_pos.2 (by linarith [Real.exp_pos (2 * lamStar)])
  -- Show `1 - 2 tStar = tanh lamStar > log (cosh lamStar) / lamStar = δ = 1 - 2 ρ_L`
  have h1m2t : 1 - 2 * tStar = Real.tanh lamStar := by
    dsimp [tStar]
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hden1 : 1 + Real.exp (2 * lamStar) ≠ 0 := by linarith [Real.exp_pos (2 * lamStar)]
    have hden2 : Real.exp lamStar + Real.exp (-lamStar) ≠ 0 := by
      linarith [Real.exp_pos lamStar, Real.exp_pos (-lamStar)]
    have hexp2 : Real.exp (2 * lamStar) = Real.exp lamStar * Real.exp lamStar := by
      rw [← Real.exp_add]; congr 1; ring
    have hprod : Real.exp lamStar * Real.exp (-lamStar) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hlhs : 1 - 2 * (1 + Real.exp (2 * lamStar))⁻¹ =
        (Real.exp (2 * lamStar) - 1) / (1 + Real.exp (2 * lamStar)) := by
      field_simp [hden1]; ring
    have hrhs : (Real.exp lamStar - Real.exp (-lamStar)) / 2 /
        ((Real.exp lamStar + Real.exp (-lamStar)) / 2) =
        (Real.exp lamStar - Real.exp (-lamStar)) / (Real.exp lamStar + Real.exp (-lamStar)) := by
      field_simp [hden2]
    rw [hlhs, hrhs, div_eq_div_iff hden1 hden2, hexp2]
    have h1 : (Real.exp lamStar * Real.exp lamStar - 1) * (Real.exp lamStar + Real.exp (-lamStar)) =
        Real.exp lamStar * Real.exp lamStar * Real.exp lamStar +
        Real.exp lamStar * (Real.exp lamStar * Real.exp (-lamStar)) -
        Real.exp lamStar - Real.exp (-lamStar) := by ring
    have h2 : (Real.exp lamStar - Real.exp (-lamStar)) * (1 + Real.exp lamStar * Real.exp lamStar) =
        Real.exp lamStar + Real.exp lamStar * Real.exp lamStar * Real.exp lamStar -
        Real.exp (-lamStar) - Real.exp lamStar * (Real.exp lamStar * Real.exp (-lamStar)) := by ring
    rw [h1, h2, hprod]; ring
  have htanh_gt : Real.log (Real.cosh lamStar) / lamStar < Real.tanh lamStar := by
    -- By MVT on `g(u) = ln cosh u` on `[0, lamStar]`: `ln cosh lamStar / lamStar = tanh c < tanh
    -- lamStar`
    have hcont_l : ContinuousOn (fun u => Real.log (Real.cosh u)) (Set.Icc 0 lamStar) :=
      (Real.continuous_cosh.log fun t => ne_of_gt (Real.cosh_pos t)).continuousOn
    have hdiff_l : ∀ u ∈ Set.Ioo 0 lamStar,
        HasDerivAt (fun t => Real.log (Real.cosh t)) (Real.tanh u) u := by
      intro u _
      refine ((Real.hasDerivAt_cosh u).log (ne_of_gt (Real.cosh_pos u))).congr_deriv ?_
      exact (Real.tanh_eq_sinh_div_cosh u).symm
    obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope _ Real.tanh hlam_pos hcont_l hdiff_l
    simp only [Real.cosh_zero, Real.log_one, sub_zero] at hceq
    rw [← hceq]
    -- `tanh` is strictly increasing because `tanh' = 1 / cosh² > 0`
    have htanh_mono : StrictMono Real.tanh := by
      refine strictMono_of_deriv_pos fun u => ?_
      have hd : HasDerivAt Real.tanh ((Real.cosh u) ^ 2)⁻¹ u := by
        have h := (Real.hasDerivAt_sinh u).div (Real.hasDerivAt_cosh u) (ne_of_gt (Real.cosh_pos u))
        have hfun : (Real.sinh / Real.cosh) = Real.tanh := by
          ext t; exact (Real.tanh_eq_sinh_div_cosh t).symm
        rw [hfun] at h
        refine h.congr_deriv ?_
        have hid := Real.cosh_sq_sub_sinh_sq u
        field_simp [ne_of_gt (Real.cosh_pos u)]; nlinarith [hid]
      rw [hd.deriv]; positivity
    exact htanh_mono hc.2
  have htStar_lt : tStar < optRadius L := by
    have hδ_eq : 1 - 2 * optRadius L = δ := by
      rw [optRadius_eq_half_sub]; dsimp [δ]; field_simp [ne_of_gt hW_pos]; ring
    dsimp [g] at hgeq
    linarith
  exact ⟨lamStar, hlam_pos, heq, htStar_pos, htStar_lt⟩

/-- Weak duality (3-line algebra): for every `t ∈ [0, e]` and every `λ > 0`,
`((1 - 2e) λ - max(λ / W, ln cosh λ)) / ln 2 ≤ ((ρ_L - e) / (ρ_L - t)) * (1 - h₂(t))`. -/
lemma dual_le_primal_list {L : ℕ} (_hL : 1 ≤ L) {e t lam : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) (ht0 : 0 ≤ t) (hte : t ≤ e) (hlam : 0 < lam) :
    ((1 - 2 * e) * lam - max (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam))) / Real.log 2 ≤
      ((optRadius L - e) / (optRadius L - t)) * (1 - binEntropy t) := by
  have hW_pos : (0 : ℝ) < (totalWeight L : ℝ) := Nat.cast_pos.2 (totalWeight_pos L)
  have hρmt : 0 < optRadius L - t := by linarith
  have hρ_lt : optRadius L < 1 / 2 := optRadius_lt_half L
  let α : ℝ := (optRadius L - e) / (optRadius L - t)
  have hα0 : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hρmt)
  have hα1 : α ≤ 1 := by dsimp [α]; rw [div_le_one hρmt]; linarith
  have h1m2e : 1 - 2 * e = (1 - α) * (1 / (totalWeight L : ℝ)) + α * (1 - 2 * t) := by
    have hδ : 1 - 2 * optRadius L = 1 / (totalWeight L : ℝ) := by
      rw [optRadius_eq_half_sub]; field_simp [ne_of_gt hW_pos]; ring
    dsimp [α]
    have he_conv : e = (1 - (optRadius L - e) / (optRadius L - t)) * optRadius L +
        ((optRadius L - e) / (optRadius L - t)) * t := by
      field_simp [ne_of_gt hρmt]; ring
    nlinarith [hδ, he_conv]
  have hmax_ge : (1 - α) * (lam / (totalWeight L : ℝ)) + α * Real.log (Real.cosh lam) ≤
      max (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam)) := by
    have h1 := le_max_left (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam))
    have h2 := le_max_right (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam))
    nlinarith
  have hdual_t := dual_term_le_binEntropy ht0 (lt_trans (lt_of_le_of_lt hte heρ) hρ_lt) hlam
  have hcomb : (1 - 2 * e) * lam - max (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam)) ≤
      α * ((1 - 2 * t) * lam - Real.log (Real.cosh lam)) := by
    have hrew : (1 - 2 * e) * lam = (1 - α) * (lam / (totalWeight L : ℝ)) +
        α * ((1 - 2 * t) * lam) := by
      rw [h1m2e]; ring
    linarith
  have hmul : α * ((1 - 2 * t) * lam - Real.log (Real.cosh lam)) ≤ α *
      ((1 - binEntropy t) * Real.log 2) :=
    mul_le_mul_of_nonneg_left hdual_t hα0
  rw [div_le_iff₀ log2_pos_denom]
  linarith

/-- **Exact Piecewise & Dual Characterization (Equations (1) and (2) of G4L-CAPACITY).**
Given `λ_* > 0` with `ln(cosh λ_*) = λ_* / W` and `t_* = (1 + exp(2 λ_*))⁻¹`, for every
`0 < e < ρ_L`:
1. `optListCapacity L e = if e ≤ t_* then 1 - h₂(e) else (2 λ_* / ln 2) * (ρ_L - e)`,
2. `∃ lam > 0, ((1 - 2e) λ - max(λ / W, ln cosh λ)) / ln 2 = optListCapacity L e`,
3. `dualListCapacity L e = optListCapacity L e`. -/
theorem optListCapacity_eq_piecewise {L : ℕ} (hL : 1 ≤ L) {e lamStar : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L)
    (hlamStar0 : 0 < lamStar)
    (hlamStarEq : Real.log (Real.cosh lamStar) = lamStar / (totalWeight L : ℝ)) :
    let tStar := (1 + Real.exp (2 * lamStar))⁻¹
    optListCapacity L e =
      (if e ≤ tStar then 1 - binEntropy e
       else (2 * lamStar / Real.log 2) * (optRadius L - e)) ∧
    (∃ lam : ℝ, 0 < lam ∧
      ((1 - 2 * e) * lam - max (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam))) /
          Real.log 2 =
        optListCapacity L e) ∧
    dualListCapacity L e = optListCapacity L e := by
  intro tStar
  have hW_pos : (0 : ℝ) < (totalWeight L : ℝ) := Nat.cast_pos.2 (totalWeight_pos L)
  have hρ_lt : optRadius L < 1 / 2 := optRadius_lt_half L
  have htStar_pos : 0 < tStar := inv_pos.2 (by linarith [Real.exp_pos (2 * lamStar)])
  have htStar_lt_half : tStar < 1 / 2 := by
    dsimp [tStar]
    have hgt1 : 1 < Real.exp (2 * lamStar) := Real.one_lt_exp_iff.2 (by linarith)
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  have hlam_tStar : (1 / 2) * Real.log ((1 - tStar) / tStar) = lamStar := by
    dsimp [tStar]
    have hden : 0 < 1 + Real.exp (2 * lamStar) := by linarith [Real.exp_pos (2 * lamStar)]
    have hrat : (1 - (1 + Real.exp (2 * lamStar))⁻¹) / (1 + Real.exp (2 * lamStar))⁻¹ =
        Real.exp (2 * lamStar) := by
      field_simp [ne_of_gt hden]; ring
    rw [hrat, Real.log_exp]; ring
  have hbdd_primal : BddBelow { val : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) e,
      val = ((optRadius L - e) / (optRadius L - t)) * (1 - binEntropy t) } := by
    refine ⟨((1 - 2 * e) * 1 - max (1 / (totalWeight L : ℝ)) (Real.log (Real.cosh 1))) /
        Real.log 2, ?_⟩
    rintro val ⟨t, ht, rfl⟩
    exact dual_le_primal_list hL he0 heρ ht.1 ht.2 (by norm_num)
  have hne_primal : ({ val : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) e,
      val = ((optRadius L - e) / (optRadius L - t)) * (1 - binEntropy t) }).Nonempty :=
    ⟨((optRadius L - e) / (optRadius L - e)) * (1 - binEntropy e), e, ⟨le_of_lt he0, le_rfl⟩, rfl⟩
  have hpart1_2 :
      optListCapacity L e =
        (if e ≤ tStar then 1 - binEntropy e
         else (2 * lamStar / Real.log 2) * (optRadius L - e)) ∧
      (∃ lam : ℝ, 0 < lam ∧
        ((1 - 2 * e) * lam - max (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam))) /
            Real.log 2 =
          optListCapacity L e) := by
    split_ifs with hle
    · -- Case 1: `e ≤ tStar`, attained by `t = e` and `λ = λ_e ≥ λ_*`
      let lam_e := (1 / 2) * Real.log ((1 - e) / e)
      have ⟨hlam_e_pos, hfe_eq⟩ := fenchel_binEntropy_eq he0 (lt_trans heρ hρ_lt)
      have hlam_e_ge : lamStar ≤ lam_e := by
        rw [← hlam_tStar]
        dsimp [lam_e]
        refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos
            (by linarith) htStar_pos) ?_) (by norm_num)
        rw [div_le_div_iff₀ htStar_pos he0]; nlinarith
      have hmax_eq : max (lam_e / (totalWeight L : ℝ)) (Real.log (Real.cosh lam_e)) =
          Real.log (Real.cosh lam_e) := by
        refine max_eq_right ?_
        have hmono := strictMonoOn_logCosh_div.monotoneOn (Set.mem_Ioi.mpr hlamStar0)
          (Set.mem_Ioi.mpr hlam_e_pos) hlam_e_ge
        have hstar : Real.log (Real.cosh lamStar) / lamStar = 1 / (totalWeight L : ℝ) := by
          rw [hlamStarEq]; field_simp [ne_of_gt hlamStar0, ne_of_gt hW_pos]
        rw [hstar] at hmono
        have hdiv_le : lam_e / (totalWeight L : ℝ) / lam_e ≤ Real.log (Real.cosh lam_e) / lam_e :=
          calc lam_e / (totalWeight L : ℝ) / lam_e = 1 / (totalWeight L : ℝ) := by
                have hlam_ne : lam_e ≠ 0 := ne_of_gt hlam_e_pos
                rw [div_right_comm, div_self hlam_ne]
            _ ≤ Real.log (Real.cosh lam_e) / lam_e := hmono
        exact (div_le_div_iff_of_pos_right hlam_e_pos).mp hdiv_le
      have hdual_val : ((1 - 2 * e) * lam_e - max (lam_e /
          (totalWeight L : ℝ)) (Real.log (Real.cosh lam_e))) / Real.log 2 =
          1 - binEntropy e := by
        rw [hmax_eq, hfe_eq]; field_simp [ne_of_gt log2_pos_denom]
      have hopt_eq : optListCapacity L e = 1 - binEntropy e := by
        refine le_antisymm ?_ ?_
        · have he_val : ((optRadius L - e) / (optRadius L - e)) * (1 -
              binEntropy e) = 1 - binEntropy e := by
            rw [div_self (by linarith), one_mul]
          rw [← he_val]
          exact csInf_le hbdd_primal ⟨e, ⟨le_of_lt he0, le_rfl⟩, rfl⟩
        · refine le_csInf hne_primal ?_
          rintro val ⟨t, ht, rfl⟩
          rw [← hdual_val]
          exact dual_le_primal_list hL he0 heρ ht.1 ht.2 hlam_e_pos
      exact ⟨hopt_eq, ⟨lam_e, hlam_e_pos, hdual_val.trans hopt_eq.symm⟩⟩
    · -- Case 2: `tStar < e < ρ_L`, attained by `t = tStar` and `λ = λ_*`
      push Not at hle
      have hdual_val : ((1 - 2 * e) * lamStar -
          max (lamStar / (totalWeight L : ℝ)) (Real.log (Real.cosh lamStar))) / Real.log 2 =
          (2 * lamStar / Real.log 2) * (optRadius L - e) := by
        rw [hlamStarEq, max_self]
        have hδ : 1 - 2 * optRadius L = 1 / (totalWeight L : ℝ) := by
          rw [optRadius_eq_half_sub]; field_simp [ne_of_gt hW_pos]; ring
        have hnum : (1 - 2 * e) * lamStar - lamStar / (totalWeight L : ℝ) =
            2 * lamStar * (optRadius L - e) := by
          have : lamStar / (totalWeight L : ℝ) = (1 - 2 * optRadius L) * lamStar := by
            rw [hδ]; ring
          linarith
        rw [hnum]; ring
      have hprimal_at_tStar :
          ((optRadius L - e) / (optRadius L - tStar)) * (1 - binEntropy tStar) =
          (2 * lamStar / Real.log 2) * (optRadius L - e) := by
        have ⟨_, hft_eq⟩ := fenchel_binEntropy_eq htStar_pos htStar_lt_half
        rw [hlam_tStar, hlamStarEq] at hft_eq
        have hδ : 1 - 2 * optRadius L = 1 / (totalWeight L : ℝ) := by
          rw [optRadius_eq_half_sub]; field_simp [ne_of_gt hW_pos]; ring
        have hnum : (1 - 2 * tStar) * lamStar - lamStar / (totalWeight L : ℝ) =
            2 * lamStar * (optRadius L - tStar) := by
          have : lamStar / (totalWeight L : ℝ) = (1 - 2 * optRadius L) * lamStar := by
            rw [hδ]; ring
          linarith
        have h1m : 1 - binEntropy tStar = 2 * lamStar * (optRadius L - tStar) / Real.log 2 := by
          rw [eq_div_iff (ne_of_gt log2_pos_denom)]; linarith
        rw [h1m]
        have hρmt : optRadius L - tStar ≠ 0 := by linarith
        field_simp [hρmt, ne_of_gt log2_pos_denom]
      have hopt_eq : optListCapacity L e = (2 * lamStar / Real.log 2) * (optRadius L - e) := by
        refine le_antisymm ?_ ?_
        · rw [← hprimal_at_tStar]
          exact csInf_le hbdd_primal ⟨tStar, ⟨le_of_lt htStar_pos, le_of_lt hle⟩, rfl⟩
        · refine le_csInf hne_primal ?_
          rintro val ⟨t, ht, rfl⟩
          rw [← hdual_val]
          exact dual_le_primal_list hL he0 heρ ht.1 ht.2 hlamStar0
      exact ⟨hopt_eq, ⟨lamStar, hlamStar0, hdual_val.trans hopt_eq.symm⟩⟩
  refine ⟨hpart1_2.1, hpart1_2.2, ?_⟩
  -- Deduce `dualListCapacity L e = optListCapacity L e`
  obtain ⟨lam0, hlam0, hlam0_eq⟩ := hpart1_2.2
  unfold dualListCapacity
  have hle_all : ∀ val ∈ { v : ℝ | ∃ lam : ℝ, 0 < lam ∧
      v = (1 - 2 * e) * lam - max (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam)) },
      val ≤ optListCapacity L e * Real.log 2 := by
    rintro val ⟨lam, hlam, rfl⟩
    rw [← div_le_iff₀ log2_pos_denom]
    refine le_csInf hne_primal ?_
    rintro pval ⟨t, ht, rfl⟩
    exact dual_le_primal_list hL he0 heρ ht.1 ht.2 hlam
  have hval0 : (1 - 2 * e) * lam0 - max (lam0 / (totalWeight L : ℝ)) (Real.log (Real.cosh lam0)) =
      optListCapacity L e * Real.log 2 := by
    rw [← hlam0_eq]; field_simp [ne_of_gt log2_pos_denom]
  have hsup_eq : sSup { v : ℝ | ∃ lam : ℝ, 0 < lam ∧
      v = (1 - 2 * e) * lam - max (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam)) } =
      optListCapacity L e * Real.log 2 := by
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨_, lam0, hlam0, rfl⟩ hle_all
    · rw [← hval0]
      exact le_csSup ⟨optListCapacity L e * Real.log 2, hle_all⟩ ⟨lam0, hlam0, rfl⟩
  rw [hsup_eq]
  field_simp [ne_of_gt log2_pos_denom]

end FeedbackListDecoding
