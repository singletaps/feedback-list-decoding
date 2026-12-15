module

public import FeedbackListDecoding.Converse
public import FeedbackListDecoding.Achievability

/-!
# Exact Zero-Rate `BSC(p)` List-Decoding Error Exponent (All `L ≥ 1`)

This file formalizes the exact zero-rate error exponent for `L`-list decoding
over a Binary Symmetric Channel `BSC(p)` (`0 < p < 1/2`) with noiseless
feedback:
  `E_{f,L}(0, p) = -log (p^ρ_L (1-p)^(1-ρ_L) + p^(1-ρ_L) (1-p)^ρ_L)`,
where `ρ_L = (2^L - 1) / (2^(L+1) - 1)`.

For `L = 1` (`ρ₁ = 1/3`), this recovers the classical Berlekamp (1964) /
Zigangirov (1976) zero-rate feedback reliability function
`-log (p^(1/3) (1-p)^(2/3) + p^(2/3) (1-p)^(1/3))`.

The two finite bounds below yield `exact_zero_rate_list_exponent` in `ZeroRate`.
1. `bsc_list_decoding_achievability`: a **universal** (`p`-independent)
   deterministic peeling-greedy strategy achieving the exact exponent with
   finite-blocklength prefactor `exp (θ * √(2 * N * log m))`.
2. `bsc_list_decoding_converse`: a matching converse for every deterministic
   strategy and `L`-list decoder when `m ≥ 2^(L+1) - 1`, using the explicit
   virtual worst-case adversary of `Converse.lean`, an exact finite-space
   martingale variance bound, and Gibbs' variational inequality.
-/

@[expose] public section

namespace FeedbackListDecoding

/-! ### 1. Exact `BSC(p)` Channel Model on Finite Transcripts `Fin N → Bool` -/

/-- Split `Fin (k + 1) → Bool` into prefix `Fin k → Bool` and final bit `Bool`. -/
def finSuccBoolEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool where
  toFun y := (Fin.init y, y (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv y := Fin.snoc_init_self y
  right_inv p := by
    ext i
    · simp [Fin.init]
    · simp

lemma sum_fin_succ_bool {k : ℕ} (F : (Fin (k + 1) → Bool) → ℝ) :
    ∑ y : Fin (k + 1) → Bool, F y =
      ∑ y₀ : Fin k → Bool, (F (Fin.snoc y₀ false) + F (Fin.snoc y₀ true)) := by
  rw [← (finSuccBoolEquiv k).symm.sum_comp]
  simp only [finSuccBoolEquiv, Equiv.coe_fn_symm_mk]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y₀ _ => ?_
  simp [add_comm]

lemma list_ofFn_snoc {k : ℕ} (y₀ : Fin k → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y₀ b) = List.ofFn y₀ ++ [b] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.length_ofFn] at h1
    by_cases hi : i < k
    · rw [List.getElem_ofFn, List.getElem_append_left (by simp [hi]), List.getElem_ofFn]
      have hcast : (⟨i, h1⟩ : Fin (k + 1)) = Fin.castSucc ⟨i, hi⟩ := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have hik : i = k := by omega
      subst i
      rw [List.getElem_ofFn, List.getElem_append_right (by simp)]
      have hlast : (⟨k, h1⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [hlast, Fin.snoc_last]
      simp

/-- Exact probability of receiving transcript `y : Fin N → Bool` over `BSC(p)`
when true message `i` is sent under `strat`. -/
noncomputable def bscTranscriptProb {m N : ℕ} (strat : FeedbackStrategy m)
    (p : ℝ) (i : Fin m) (y : Fin N → Bool) : ℝ :=
  let c := mismatchCount strat (List.ofFn y) i
  p ^ c * (1 - p) ^ (N - c)

/-- Exact `BSC(p)` list-decoding miss probability for true message `i`. -/
noncomputable def bscMissProb {m N : ℕ} (strat : FeedbackStrategy m)
    (dec : ListDecoder m) (p : ℝ) (i : Fin m) : ℝ :=
  ∑ y : Fin N → Bool,
    if i ∉ dec (List.ofFn y) then bscTranscriptProb strat p i y else 0

lemma bscTranscriptProb_nonneg {m N : ℕ} (strat : FeedbackStrategy m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin m) (y : Fin N → Bool) :
    0 ≤ bscTranscriptProb strat p i y := by
  unfold bscTranscriptProb
  exact mul_nonneg (pow_nonneg hp0 _) (pow_nonneg (by linarith) _)

/-- Sanity check: `bscTranscriptProb` sums to `1` over all `2^N` transcripts. -/
lemma sum_bscTranscriptProb_eq_one {m : ℕ} (strat : FeedbackStrategy m)
    (p : ℝ) (i : Fin m) :
    ∀ N : ℕ, ∑ y : Fin N → Bool, bscTranscriptProb strat p i y = 1
  | 0 => by
    simp [bscTranscriptProb]
  | N + 1 => by
    rw [sum_fin_succ_bool]
    have hstep : ∀ y₀ : Fin N → Bool,
        bscTranscriptProb strat p i (Fin.snoc y₀ false) +
        bscTranscriptProb strat p i (Fin.snoc y₀ true) =
        bscTranscriptProb strat p i y₀ := by
      intro y₀
      unfold bscTranscriptProb
      rw [list_ofFn_snoc, list_ofFn_snoc, mismatchCount_append_singleton,
        mismatchCount_append_singleton]
      set c := mismatchCount strat (List.ofFn y₀) i
      have hc : c ≤ N := by simpa using mismatchCount_le_length strat (List.ofFn y₀) i
      cases strat (List.ofFn y₀) i
      · simp only [ne_eq, not_true_eq_false, ↓reduceIte, add_zero, Bool.false_eq_true,
          not_false_eq_true]
        have hsub1 : N + 1 - c = (N - c) + 1 := by omega
        have hsub2 : N + 1 - (c + 1) = N - c := by omega
        rw [hsub1, hsub2, pow_succ, pow_succ]
        ring
      · simp only [ne_eq, Bool.true_eq_false, not_false_eq_true, ↓reduceIte,
          not_true_eq_false, add_zero]
        have hsub1 : N + 1 - (c + 1) = N - c := by omega
        have hsub2 : N + 1 - c = (N - c) + 1 := by omega
        rw [hsub1, hsub2, pow_succ, pow_succ]
        ring
    simp_rw [hstep]
    exact sum_bscTranscriptProb_eq_one strat p i N

/-- Channel log-likelihood parameter `θ(p) = (1/2) log((1-p)/p)`. -/
noncomputable def bscTheta (p : ℝ) : ℝ :=
  Real.log ((1 - p) / p) / 2

lemma bscTheta_pos {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : 0 < bscTheta p := by
  unfold bscTheta
  have hgt : 1 < (1 - p) / p := by
    rw [one_lt_div hp0]; linarith
  exact div_pos (Real.log_pos hgt) (by norm_num)

lemma bscTranscriptProb_eq_exp_mismatch {m N : ℕ} (strat : FeedbackStrategy m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : Fin m) (y : Fin N → Bool) :
    bscTranscriptProb strat p i y =
      (1 - p) ^ N * Real.exp (-2 * bscTheta p * (mismatchCount strat (List.ofFn y) i : ℝ)) := by
  unfold bscTranscriptProb bscTheta
  set c := mismatchCount strat (List.ofFn y) i
  have hc : c ≤ N := by simpa using mismatchCount_le_length strat (List.ofFn y) i
  have hq0 : 0 < 1 - p := by linarith
  have hexp_one : Real.exp (-2 * (Real.log ((1 - p) / p) / 2)) = p / (1 - p) := by
    have hlog_inv : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by
      rw [← Real.log_inv, inv_div]
    have harg : -2 * (Real.log ((1 - p) / p) / 2) = Real.log (p / (1 - p)) := by
      rw [hlog_inv]; ring
    rw [harg, Real.exp_log (div_pos hp0 hq0)]
  have hexp_c : Real.exp (-2 * (Real.log ((1 - p) / p) / 2) * (c : ℝ)) = (p / (1 - p)) ^ c := by
    rw [mul_comm, Real.exp_nat_mul, hexp_one]
  rw [hexp_c, div_pow]
  have hsplit : (1 - p) ^ N = (1 - p) ^ c * (1 - p) ^ (N - c) := by
    rw [← pow_add, Nat.add_sub_of_le hc]
  rw [hsplit]
  have hne : (1 - p) ^ c ≠ 0 := pow_ne_zero c hq0.ne'
  field_simp [hne]

lemma bscTranscriptProb_eq_exp_centered {m N : ℕ} (strat : FeedbackStrategy m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : Fin m) (y : Fin N → Bool) :
    bscTranscriptProb strat p i y =
      (p * (1 - p)) ^ ((N : ℝ) / 2) *
        Real.exp (bscTheta p * centeredState strat (List.ofFn y) i) := by
  rw [bscTranscriptProb_eq_exp_mismatch strat hp0 hp1 i y]
  unfold centeredState
  simp only [List.length_ofFn]
  have hq0 : 0 < 1 - p := by linarith
  have harg : bscTheta p * ((N : ℝ) - 2 * (mismatchCount strat (List.ofFn y) i : ℝ)) =
      bscTheta p * (N : ℝ) + (-2 * bscTheta p * (mismatchCount strat (List.ofFn y) i : ℝ)) := by
    ring
  rw [harg, Real.exp_add, ← mul_assoc]
  congr 1
  unfold bscTheta
  have h1 : (p * (1 - p)) ^ ((N : ℝ) / 2) = (Real.sqrt (p * (1 - p))) ^ N := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have h2 : Real.exp (Real.log ((1 - p) / p) / 2 * (N : ℝ)) = (Real.sqrt ((1 - p) / p)) ^ N := by
    have hmul : Real.log ((1 - p) / p) / 2 * (N : ℝ) = (N : ℝ) * (Real.log ((1 - p) / p) / 2) := by
      ring
    rw [hmul, Real.exp_nat_mul]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hq0 hp0)]
    congr 1; ring
  rw [h1, h2, ← mul_pow]
  congr 1
  rw [← Real.sqrt_mul (by positivity)]
  have hsimp : p * (1 - p) * ((1 - p) / p) = (1 - p) ^ 2 := by
    field_simp [hp0.ne']
  rw [hsimp, Real.sqrt_sq hq0.le]

/-- Core algebraic identity:
`2 * √(p (1-p)) * cosh(θ(p) / W_L) = p^ρ_L (1-p)^(1-ρ_L) + p^(1-ρ_L) (1-p)^ρ_L`. -/
lemma two_sqrt_cosh_eq_bscBase (L : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 * Real.sqrt (p * (1 - p)) * Real.cosh (bscTheta p / (totalWeight L : ℝ)) =
      p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
      p ^ (1 - optRadius L) * (1 - p) ^ optRadius L := by
  have hq0 : 0 < 1 - p := by linarith
  have hW : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
  rw [Real.cosh_eq]
  have hsimp : 2 * Real.sqrt (p * (1 - p)) *
      ((Real.exp (bscTheta p / (totalWeight L : ℝ)) +
        Real.exp (-(bscTheta p / (totalWeight L : ℝ)))) / 2) =
      Real.sqrt (p * (1 - p)) * Real.exp (bscTheta p / (totalWeight L : ℝ)) +
      Real.sqrt (p * (1 - p)) * Real.exp (-(bscTheta p / (totalWeight L : ℝ))) := by
    ring
  rw [hsimp]
  have hsq : Real.sqrt (p * (1 - p)) = p ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_mul hp0.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
  have hexp_pos : Real.exp (bscTheta p / (totalWeight L : ℝ)) =
      (1 - p) ^ ((1 : ℝ) / (2 * (totalWeight L : ℝ))) *
      p ^ (-((1 : ℝ) / (2 * (totalWeight L : ℝ)))) := by
    unfold bscTheta
    rw [Real.log_div hq0.ne' hp0.ne']
    have hsplit : (Real.log (1 - p) - Real.log p) / 2 / (totalWeight L : ℝ) =
        Real.log (1 - p) * (1 / (2 * (totalWeight L : ℝ))) +
        Real.log p * (-(1 / (2 * (totalWeight L : ℝ)))) := by
      field_simp [hW.ne']; ring
    rw [hsplit, Real.exp_add, ← Real.rpow_def_of_pos hq0, ← Real.rpow_def_of_pos hp0]
  have hexp_neg : Real.exp (-(bscTheta p / (totalWeight L : ℝ))) =
      (1 - p) ^ (-((1 : ℝ) / (2 * (totalWeight L : ℝ)))) *
      p ^ ((1 : ℝ) / (2 * (totalWeight L : ℝ))) := by
    unfold bscTheta
    rw [Real.log_div hq0.ne' hp0.ne']
    have hsplit : -((Real.log (1 - p) - Real.log p) / 2 / (totalWeight L : ℝ)) =
        Real.log (1 - p) * (-(1 / (2 * (totalWeight L : ℝ)))) +
        Real.log p * (1 / (2 * (totalWeight L : ℝ))) := by
      field_simp [hW.ne']; ring
    rw [hsplit, Real.exp_add, ← Real.rpow_def_of_pos hq0, ← Real.rpow_def_of_pos hp0]
  have he1 : (1 : ℝ) / 2 + -((1 : ℝ) / (2 * (totalWeight L : ℝ))) = optRadius L := by
    rw [optRadius_eq_half_sub]; field_simp [hW.ne']; ring
  have he2 : (1 : ℝ) / 2 + (1 : ℝ) / (2 * (totalWeight L : ℝ)) = 1 - optRadius L := by
    rw [one_sub_optRadius]; field_simp [hW.ne']
  have h1 : Real.sqrt (p * (1 - p)) * Real.exp (bscTheta p / (totalWeight L : ℝ)) =
      p ^ optRadius L * (1 - p) ^ (1 - optRadius L) := by
    rw [hsq, hexp_pos]
    have hrearr :
        p ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / 2) *
          ((1 - p) ^ ((1 : ℝ) / (2 * (totalWeight L : ℝ))) *
           p ^ (-((1 : ℝ) / (2 * (totalWeight L : ℝ))))) =
        (p ^ ((1 : ℝ) / 2) * p ^ (-((1 : ℝ) / (2 * (totalWeight L : ℝ))))) *
        ((1 - p) ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / (2 * (totalWeight L : ℝ)))) := by
      ring
    rw [hrearr, ← Real.rpow_add hp0, ← Real.rpow_add hq0, he1, he2]
  have h2 : Real.sqrt (p * (1 - p)) * Real.exp (-(bscTheta p / (totalWeight L : ℝ))) =
      p ^ (1 - optRadius L) * (1 - p) ^ optRadius L := by
    rw [hsq, hexp_neg]
    have hrearr :
        p ^ ((1 : ℝ) / 2) * (1 - p) ^ ((1 : ℝ) / 2) *
          ((1 - p) ^ (-((1 : ℝ) / (2 * (totalWeight L : ℝ)))) *
           p ^ ((1 : ℝ) / (2 * (totalWeight L : ℝ)))) =
        (p ^ ((1 : ℝ) / 2) * p ^ ((1 : ℝ) / (2 * (totalWeight L : ℝ)))) *
        ((1 - p) ^ ((1 : ℝ) / 2) * (1 - p) ^ (-((1 : ℝ) / (2 * (totalWeight L : ℝ))))) := by
      ring
    rw [hrearr, ← Real.rpow_add hp0, ← Real.rpow_add hq0, he2, he1]
  rw [h1, h2]

/-! ### 2. Universal `BSC(p)` Achievability (Independent of `p`) -/

/-- Reverse-accumulated martingale sum `M(ys)` for fixed scale `β`. -/
noncomputable def fixedBetaMartSumRev {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (β : ℝ) :
    List Bool → ℝ
  | [] => 0
  | b :: revPrefix =>
    let x := scheduleStateRev L hm (fun _ => β) revPrefix
    fixedBetaMartSumRev L hm β revPrefix + signVal b * peelingDelta L hm β x

lemma fixedBeta_smoothPot_le_mart {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (ys : List Bool) :
    smoothPot L β (centeredState (scheduleStrategy L hm (fun _ => β)) ys) ≤
      fixedBetaMartSumRev L hm β ys.reverse +
        (ys.length : ℝ) * ((totalWeight L : ℝ) / (2 * β)) := by
  induction ys using List.reverseRecOn with
  | nil =>
    have h0 : centeredState (scheduleStrategy L hm (fun _ => β)) [] = fun _ => 0 := by
      funext i; exact centeredState_nil _ i
    rw [h0]
    simp only [List.reverse_nil, fixedBetaMartSumRev, List.length_nil, Nat.cast_zero, zero_mul,
      add_zero]
    exact smoothPot_zero_le_zero L hm hβ
  | append_singleton ys b ih =>
    rw [centeredState_scheduleStrategy_append]
    set x := centeredState (scheduleStrategy L hm (fun _ => β)) ys
    have hone := smoothPot_step_quad L hm hβ x b
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [fixedBetaMartSumRev, scheduleStateRev_eq_centeredState, List.length_append,
      List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith

lemma cosh_le_cosh_of_abs_le {x y : ℝ} (h : |x| ≤ y) : Real.cosh x ≤ Real.cosh y := by
  have h1 : x ≤ y := (abs_le.1 h).2
  have h2 : -x ≤ y := by linarith [(abs_le.1 h).1]
  rw [Real.cosh_eq, Real.cosh_eq]
  have h0 : 0 ≤ y := le_trans (abs_nonneg x) h
  -- `cosh` is symmetric and increasing on `[0, ∞)`: `exp |x| + exp (-|x|) ≤ exp y + exp (-y)`
  have hrew : Real.exp x + Real.exp (-x) = Real.exp |x| + Real.exp (-|x|) := by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, neg_neg, add_comm]
  rw [hrew]
  have hdiff : (Real.exp y + Real.exp (-y)) - (Real.exp |x| + Real.exp (-|x|)) =
      (Real.exp y - Real.exp |x|) * (1 - Real.exp (-(y + |x|))) := by
    have hmul1 : Real.exp y * Real.exp (-(y + |x|)) = Real.exp (-|x|) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul2 : Real.exp |x| * Real.exp (-(y + |x|)) = Real.exp (-y) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith [show (Real.exp y - Real.exp |x|) * (1 - Real.exp (-(y + |x|))) =
      Real.exp y - Real.exp |x| - Real.exp y * Real.exp (-(y + |x|)) +
      Real.exp |x| * Real.exp (-(y + |x|)) by ring]
  have hf1 : 0 ≤ Real.exp y - Real.exp |x| := by linarith [Real.exp_le_exp.2 h]
  have hf2 : 0 ≤ 1 - Real.exp (-(y + |x|)) := by
    have : -(y + |x|) ≤ 0 := by linarith [abs_nonneg x]
    linarith [Real.exp_le_one_iff.2 this]
  nlinarith [mul_nonneg hf1 hf2]

/-- Exponential martingale peel: summing `exp(c * M(y))` over all `y : Fin N → Bool`
is bounded by `(2 * cosh c)^N` whenever each step satisfies `|δ| ≤ 1`. -/
lemma sum_exp_fixedBetaMartSum_le {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β c : ℝ}
    (hβ : 0 < β) (hc : 0 ≤ c) :
    ∀ N : ℕ,
      ∑ y : Fin N → Bool, Real.exp (c * fixedBetaMartSumRev L hm β (List.ofFn y).reverse) ≤
        (2 * Real.cosh c) ^ N
  | 0 => by
    simp [fixedBetaMartSumRev]
  | N + 1 => by
    rw [sum_fin_succ_bool]
    have hstep : ∀ y₀ : Fin N → Bool,
        Real.exp (c * fixedBetaMartSumRev L hm β (List.ofFn (Fin.snoc y₀ false)).reverse) +
        Real.exp (c * fixedBetaMartSumRev L hm β (List.ofFn (Fin.snoc y₀ true)).reverse) ≤
        Real.exp (c * fixedBetaMartSumRev L hm β (List.ofFn y₀).reverse) * (2 * Real.cosh c) := by
      intro y₀
      rw [list_ofFn_snoc, list_ofFn_snoc, List.reverse_append, List.reverse_append]
      simp only [List.reverse_singleton, List.singleton_append, fixedBetaMartSumRev,
        signVal_false, signVal_true, neg_one_mul, one_mul]
      set M₀ := fixedBetaMartSumRev L hm β (List.ofFn y₀).reverse
      set δ := peelingDelta L hm β (scheduleStateRev L hm (fun _ => β) (List.ofFn y₀).reverse)
      have hδ : |δ| ≤ 1 := abs_peelingDelta_le_one L hm hβ _
      have hrew : Real.exp (c * (M₀ + -δ)) + Real.exp (c * (M₀ + δ)) =
          Real.exp (c * M₀) * (2 * Real.cosh (c * δ)) := by
        rw [Real.cosh_eq]
        have h1 : c * (M₀ + -δ) = c * M₀ + -(c * δ) := by ring
        have h2 : c * (M₀ + δ) = c * M₀ + c * δ := by ring
        rw [h1, h2, Real.exp_add, Real.exp_add]
        ring
      rw [hrew]
      have hcosh : Real.cosh (c * δ) ≤ Real.cosh c := by
        refine cosh_le_cosh_of_abs_le ?_
        rw [abs_mul, abs_of_nonneg hc]
        nlinarith
      have hexp0 : 0 ≤ Real.exp (c * M₀) := (Real.exp_pos _).le
      nlinarith
    calc
      ∑ y₀ : Fin N → Bool,
          (Real.exp (c * fixedBetaMartSumRev L hm β (List.ofFn (Fin.snoc y₀ false)).reverse) +
           Real.exp (c * fixedBetaMartSumRev L hm β (List.ofFn (Fin.snoc y₀ true)).reverse))
        ≤ ∑ y₀ : Fin N → Bool,
            Real.exp (c * fixedBetaMartSumRev L hm β (List.ofFn y₀).reverse) * (2 * Real.cosh c) :=
          Finset.sum_le_sum fun y₀ _ => hstep y₀
      _ = (∑ y₀ : Fin N → Bool,
            Real.exp (c * fixedBetaMartSumRev L hm β (List.ofFn y₀).reverse)) * (2 * Real.cosh c) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (2 * Real.cosh c) ^ N * (2 * Real.cosh c) :=
          mul_le_mul_of_nonneg_right (sum_exp_fixedBetaMartSum_le L hm hβ hc N) (by
            have : 0 < Real.cosh c := Real.cosh_pos c; linarith)
      _ = (2 * Real.cosh c) ^ (N + 1) := by rw [pow_succ]

/-- Universal (`p`-independent) `BSC(p)` strategy at blocklength `N`. -/
noncomputable def universalBscStrategy {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (N : ℕ) :
    FeedbackStrategy m :=
  scheduleStrategy L hm (fun _ => Real.sqrt ((N : ℝ) / (2 * Real.log (m : ℝ))))

/-- **Theorem (Universal `BSC(p)` List-Decoding Achievability for all `L ≥ 1`).**
The `p`-independent deterministic strategy `universalBscStrategy L hm N` together
with `minMismatchListDecoder` gives the exponential base
`p^ρ_L (1-p)^(1-ρ_L) + p^(1-ρ_L) (1-p)^ρ_L` simultaneously for every true message
`i : Fin m` and every `p ∈ (0, 1/2)`. -/
theorem bsc_list_decoding_achievability {L m N : ℕ} (hL : 1 ≤ L) (hm : L + 1 ≤ m)
    (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (i : Fin m) :
    let strat := universalBscStrategy L hm N
    let dec := minMismatchListDecoder strat L
    bscMissProb (N := N) strat dec p i ≤
      Real.exp (bscTheta p * Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ))) *
        (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
          p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N := by
  have hm2 : 2 ≤ m := by omega
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hWpos : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
  have hθ : 0 < bscTheta p := bscTheta_pos hp0 hp
  have hp1 : p < 1 := by linarith
  set β := Real.sqrt ((N : ℝ) / (2 * Real.log (m : ℝ)))
  have hβ : 0 < β := Real.sqrt_pos.2 (div_pos hNpos (by positivity))
  set strat := universalBscStrategy L hm N
  set dec := minMismatchListDecoder strat L
  -- Step 1: On any transcript `y` where `i ∉ dec (List.ofFn y)`, we have `x_i ≤ sortedDesc x ⟨L,
  -- _⟩`.
  have hmiss_le : ∀ y : Fin N → Bool,
      (if i ∉ dec (List.ofFn y) then bscTranscriptProb strat p i y else 0) ≤
        (p * (1 - p)) ^ ((N : ℝ) / 2) *
          Real.exp (bscTheta p * (fixedBetaMartSumRev L hm β (List.ofFn y).reverse /
              (totalWeight L : ℝ) +
            Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ)))) := by
    intro y
    by_cases hnot : i ∉ dec (List.ofFn y)
    · simp only [hnot]
      rw [bscTranscriptProb_eq_exp_centered strat hp0 hp1 i y]
      set x := centeredState strat (List.ofFn y)
      have hxi_le_kth : x i ≤ sortedDesc x ⟨L, by omega⟩ := by
        by_contra hgt
        push Not at hgt
        have hcard_gt := card_filter_gt_le_of_sortedDesc_le x L hm le_rfl
        -- All `j` with `mismatchCount ≤ mismatchCount i` satisfy `x j ≥ x i > sortedDesc x ⟨L, _⟩`
        have hsub :
            (Finset.univ.filter fun j : Fin m =>
              (mismatchCount strat (List.ofFn y) j : ℝ) ≤
                (mismatchCount strat (List.ofFn y) i : ℝ)) ⊆
            (Finset.univ.filter fun j : Fin m => sortedDesc x ⟨L, by omega⟩ < x j) := by
          intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ j, ?_⟩
          have hxj : x i ≤ x j := by
            unfold x centeredState; linarith [hj.2]
          linarith
        have hcard_le : (Finset.univ.filter fun j : Fin m =>
            (mismatchCount strat (List.ofFn y) j : ℝ) ≤
              (mismatchCount strat (List.ofFn y) i : ℝ)).card ≤ L :=
          le_trans (Finset.card_le_card hsub) hcard_gt
        exact hnot (mem_minMismatchListDecoder_of_card_le strat L (List.ofFn y) _ hcard_le le_rfl)
      -- Bound `sortedDesc x ⟨L, _⟩` via `fixedBeta_smoothPot_le_mart`
      have hpot := fixedBeta_smoothPot_le_mart L hm hβ (List.ofFn y)
      have hlow1 := smoothPot_ge_self_sub L hm hβ x
      have hlow2 := totalWeight_mul_kth_le_dyadicOrderPot L hm x
      have hbal : (N : ℝ) / (2 * β) + β * Real.log (m : ℝ) =
          Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ)) := by
        have hsq : β * β = (N : ℝ) / (2 * Real.log (m : ℝ)) := Real.mul_self_sqrt (by positivity)
        have hprod : (2 * β * Real.log (m : ℝ)) ^ 2 = 2 * (N : ℝ) * Real.log (m : ℝ) := by
          have : (2 * β * Real.log (m : ℝ)) ^ 2 = 4 * (β * β) * (Real.log (m : ℝ)) ^ 2 := by ring
          rw [this, hsq]
          field_simp [hlogm.ne']
          ring
        have h2βlog : 2 * β * Real.log (m : ℝ) = Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ)) := by
          rw [← hprod, Real.sqrt_sq (by positivity)]
        have h1 : (N : ℝ) / (2 * β) = β * Real.log (m : ℝ) := by
          rw [div_eq_iff (by positivity : 2 * β ≠ 0)]
          have : β * Real.log (m : ℝ) * (2 * β) = 2 * (β * β) * Real.log (m : ℝ) := by ring
          rw [this, hsq]
          field_simp [hlogm.ne']
        linarith
      have hlen : (List.ofFn y).length = N := List.length_ofFn
      rw [hlen] at hpot
      have hpot' : smoothPot L β x ≤
          fixedBetaMartSumRev L hm β (List.ofFn y).reverse +
            (N : ℝ) * ((totalWeight L : ℝ) / (2 * β)) := hpot
      have hWx : (totalWeight L : ℝ) * sortedDesc x ⟨L, by omega⟩ ≤
          fixedBetaMartSumRev L hm β (List.ofFn y).reverse +
            (totalWeight L : ℝ) * Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ)) := by
        have hrew :
            (N : ℝ) * ((totalWeight L : ℝ) / (2 * β)) + (totalWeight L : ℝ) * β * Real.log (m : ℝ) =
            (totalWeight L : ℝ) * ((N : ℝ) / (2 * β) + β * Real.log (m : ℝ)) := by ring
        rw [hbal] at hrew
        linarith
      have hxK : sortedDesc x ⟨L, by omega⟩ ≤
          fixedBetaMartSumRev L hm β (List.ofFn y).reverse / (totalWeight L : ℝ) +
            Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ)) := by
        have hmul : (totalWeight L : ℝ) * sortedDesc x ⟨L, by omega⟩ ≤
            (totalWeight L : ℝ) *
              (fixedBetaMartSumRev L hm β (List.ofFn y).reverse / (totalWeight L : ℝ) +
                Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ))) := by
          have hrew : (totalWeight L : ℝ) *
              (fixedBetaMartSumRev L hm β (List.ofFn y).reverse / (totalWeight L : ℝ) +
                Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ))) =
            fixedBetaMartSumRev L hm β (List.ofFn y).reverse +
              (totalWeight L : ℝ) * Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ)) := by
            field_simp [hWpos.ne']
          linarith
        exact le_of_mul_le_mul_left hmul hWpos
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_trans hxi_le_kth hxK) hθ.le))
        (Real.rpow_nonneg (by positivity) _)
    · simp only [hnot, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.exp_pos _).le
  -- Step 2: Sum over all `y : Fin N → Bool` and peel via `sum_exp_fixedBetaMartSum_le`
  unfold bscMissProb
  calc
    ∑ y : Fin N → Bool, (if i ∉ dec (List.ofFn y) then bscTranscriptProb strat p i y else 0)
      ≤ ∑ y : Fin N → Bool,
          (p * (1 - p)) ^ ((N : ℝ) / 2) *
            Real.exp (bscTheta p *
              (fixedBetaMartSumRev L hm β (List.ofFn y).reverse / (totalWeight L : ℝ) +
                Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ)))) :=
        Finset.sum_le_sum fun y _ => hmiss_le y
    _ = Real.exp (bscTheta p * Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ))) *
          (p * (1 - p)) ^ ((N : ℝ) / 2) *
          ∑ y : Fin N → Bool,
            Real.exp ((bscTheta p / (totalWeight L : ℝ)) *
              fixedBetaMartSumRev L hm β (List.ofFn y).reverse) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        have harg : bscTheta p *
            (fixedBetaMartSumRev L hm β (List.ofFn y).reverse / (totalWeight L : ℝ) +
              Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ))) =
            bscTheta p * Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ)) +
            (bscTheta p / (totalWeight L : ℝ)) *
                fixedBetaMartSumRev L hm β (List.ofFn y).reverse := by
          ring
        rw [harg, Real.exp_add]; ring
    _ ≤ Real.exp (bscTheta p * Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ))) *
          (p * (1 - p)) ^ ((N : ℝ) / 2) *
          (2 * Real.cosh (bscTheta p / (totalWeight L : ℝ))) ^ N := by
        exact mul_le_mul_of_nonneg_left
          (sum_exp_fixedBetaMartSum_le L hm hβ (div_nonneg hθ.le hWpos.le) N)
          (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (by positivity) _))
    _ = Real.exp (bscTheta p * Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ))) *
          (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
            p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N := by
        rw [mul_assoc]
        congr 1
        have hpow : (p * (1 - p)) ^ ((N : ℝ) / 2) = (Real.sqrt (p * (1 - p))) ^ N := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1; ring
        rw [hpow, ← mul_pow, ← two_sqrt_cosh_eq_bscBase L hp0 hp1]
        congr 1; ring

/-! ### 3. Matching `BSC(p)` Converse via Noisy Virtual Adversary + Martingale + Gibbs -/

/-- Run the deterministic virtual adversary for `k ≤ N` rounds while flipping
its virtual answer `b'` whenever `ξ t = true`. The virtual state only sees `b'`. -/
def runNoisyVirtualAdv {m : ℕ} (strat : FeedbackStrategy m) (theta : ℤ) (N : ℕ)
    (initSt : VirtualAdvState m) :
    (k : ℕ) → (Fin k → Bool) → List Bool × VirtualAdvState m
  | 0, _ => ([], initSt)
  | k + 1, ξ =>
    let prev := runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ)
    let res := virtualAdvStep theta (N - k) prev.2 (strat prev.1)
    let bActual := if ξ (Fin.last k) then !res.1 else res.1
    (prev.1 ++ [bActual], res.2)

lemma runNoisyVirtualAdv_len {m : ℕ} (strat : FeedbackStrategy m) (theta : ℤ) (N : ℕ)
    (initSt : VirtualAdvState m) :
    ∀ (k : ℕ) (ξ : Fin k → Bool), (runNoisyVirtualAdv strat theta N initSt k ξ).1.length = k
  | 0, _ => rfl
  | k + 1, ξ => by
    simp only [runNoisyVirtualAdv, List.length_append, List.length_singleton]
    rw [runNoisyVirtualAdv_len strat theta N initSt k (Fin.init ξ)]

lemma runNoisyVirtualAdv_inj {m : ℕ} (strat : FeedbackStrategy m) (theta : ℤ) (N : ℕ)
    (initSt : VirtualAdvState m) :
    ∀ (k : ℕ), Function.Injective fun ξ : Fin k → Bool =>
      (runNoisyVirtualAdv strat theta N initSt k ξ).1
  | 0 => fun ξ₁ ξ₂ _ => Subsingleton.elim ξ₁ ξ₂
  | k + 1 => fun ξ₁ ξ₂ h => by
    simp only [runNoisyVirtualAdv] at h
    have hlen1 := runNoisyVirtualAdv_len strat theta N initSt k (Fin.init ξ₁)
    have hlen2 := runNoisyVirtualAdv_len strat theta N initSt k (Fin.init ξ₂)
    have ⟨hpref, hbit⟩ := List.append_inj h (by omega)
    have hinit : Fin.init ξ₁ = Fin.init ξ₂ := runNoisyVirtualAdv_inj strat theta N initSt k hpref
    have hlast_eq : (if ξ₁ (Fin.last k) then !(virtualAdvStep theta (N - k)
          (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).2
          (strat (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).1)).1
        else (virtualAdvStep theta (N - k)
          (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).2
          (strat (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).1)).1) =
      (if ξ₂ (Fin.last k) then !(virtualAdvStep theta (N - k)
          (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).2
          (strat (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).1)).1
        else (virtualAdvStep theta (N - k)
          (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).2
          (strat (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).1)).1) := by
      rw [hinit] at hbit ⊢
      simpa using hbit
    set b' := (virtualAdvStep theta (N - k)
      (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).2
      (strat (runNoisyVirtualAdv strat theta N initSt k (Fin.init ξ₁)).1)).1
    have hlast : ξ₁ (Fin.last k) = ξ₂ (Fin.last k) := by
      cases h1 : ξ₁ (Fin.last k) <;> cases h2 : ξ₂ (Fin.last k) <;> cases b' <;>
        simp_all
    rw [← Fin.snoc_init_self ξ₁, ← Fin.snoc_init_self ξ₂, hinit, hlast]

lemma runNoisyVirtualAdv_inv {m : ℕ} (strat : FeedbackStrategy m)
    {S0 : Finset (Fin m)} {L N : ℕ} {theta : ℤ} {initSt : VirtualAdvState m}
    (hinit : VirtualAdvInv S0 L theta N initSt) :
    ∀ (k : ℕ), k ≤ N → ∀ (ξ : Fin k → Bool),
      VirtualAdvInv S0 L theta (N - k) (runNoisyVirtualAdv strat theta N initSt k ξ).2
  | 0, _, _ => by simpa [runNoisyVirtualAdv] using hinit
  | k + 1, hk, ξ => by
    simp only [runNoisyVirtualAdv]
    have hprev := runNoisyVirtualAdv_inv strat hinit k (by omega) (Fin.init ξ)
    have hsub : N - k = (N - (k + 1)) + 1 := by omega
    rw [hsub] at hprev ⊢
    exact virtualAdvStep_inv hprev _

/-- Product `Bern(z)^k` distribution on flip vectors `ξ : Fin k → Bool`. -/
def noiseProb (z : ℝ) : (k : ℕ) → (Fin k → Bool) → ℝ
  | 0, _ => 1
  | k + 1, ξ => noiseProb z k (Fin.init ξ) * (if ξ (Fin.last k) then z else 1 - z)

lemma noiseProb_pos {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ (k : ℕ) (ξ : Fin k → Bool), 0 < noiseProb z k ξ
  | 0, _ => by simp [noiseProb]
  | k + 1, ξ => by
    unfold noiseProb
    apply mul_pos (noiseProb_pos hz0 hz1 k (Fin.init ξ))
    split_ifs <;> linarith

lemma sum_noiseProb (z : ℝ) :
    ∀ k : ℕ, ∑ ξ : Fin k → Bool, noiseProb z k ξ = 1
  | 0 => by simp [noiseProb]
  | k + 1 => by
    rw [sum_fin_succ_bool]
    have hstep : ∀ ξ₀ : Fin k → Bool,
        noiseProb z (k + 1) (Fin.snoc ξ₀ false) + noiseProb z (k + 1) (Fin.snoc ξ₀ true) =
        noiseProb z k ξ₀ := by
      intro ξ₀
      simp only [noiseProb, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [hstep]
    exact sum_noiseProb z k

/-- Exact Shannon entropy of `noiseProb z k`:
`-∑ ξ, Q(ξ) log Q(ξ) = k * (-z log z - (1-z) log(1-z))`. -/
lemma neg_sum_noiseProb_log {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ k : ℕ,
      -∑ ξ : Fin k → Bool, noiseProb z k ξ * Real.log (noiseProb z k ξ) =
        (k : ℝ) * (-z * Real.log z - (1 - z) * Real.log (1 - z))
  | 0 => by simp [noiseProb]
  | k + 1 => by
    rw [sum_fin_succ_bool]
    have h1z : 0 < 1 - z := by linarith
    have hstep : ∀ ξ₀ : Fin k → Bool,
        noiseProb z (k + 1) (Fin.snoc ξ₀ false) * Real.log (noiseProb z (k +
            1) (Fin.snoc ξ₀ false)) +
        noiseProb z (k + 1) (Fin.snoc ξ₀ true) * Real.log (noiseProb z (k + 1) (Fin.snoc ξ₀ true)) =
        noiseProb z k ξ₀ * Real.log (noiseProb z k ξ₀) +
        noiseProb z k ξ₀ * (z * Real.log z + (1 - z) * Real.log (1 - z)) := by
      intro ξ₀
      have hq : 0 < noiseProb z k ξ₀ := noiseProb_pos hz0 hz1 k ξ₀
      simp only [noiseProb, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
      rw [Real.log_mul hq.ne' h1z.ne', Real.log_mul hq.ne' hz0.ne']
      ring
    simp_rw [hstep, Finset.sum_add_distrib, ← Finset.sum_mul, sum_noiseProb, one_mul]
    have ih := neg_sum_noiseProb_log hz0 hz1 k
    push_cast
    linarith

/-- Martingale discrepancy `M_i(k, ξ) = c_i(y) - (z * k + (1 - 2z) * c'_i(ξ))`. -/
def martDiff {m : ℕ} (strat : FeedbackStrategy m) (theta : ℤ) (N : ℕ)
    (initSt : VirtualAdvState m) (z : ℝ) (i : Fin m) (k : ℕ) (ξ : Fin k → Bool) : ℝ :=
  let out := runNoisyVirtualAdv strat theta N initSt k ξ
  (mismatchCount strat out.1 i : ℝ) - (z * (k : ℝ) + (1 - 2 * z) * (out.2.counts i : ℝ))

/-- Exact zero mean and `k * z * (1 - z)` second moment of `martDiff`. -/
lemma martDiff_moments {m : ℕ} (strat : FeedbackStrategy m) (theta : ℤ) (N : ℕ)
    (initSt : VirtualAdvState m) (h0 : ∀ i, initSt.counts i = 0) (z : ℝ) (i : Fin m) :
    ∀ k : ℕ,
      (∑ ξ : Fin k → Bool, noiseProb z k ξ * martDiff strat theta N initSt z i k ξ = 0) ∧
      (∑ ξ : Fin k → Bool, noiseProb z k ξ * (martDiff strat theta N initSt z i k ξ) ^ 2 =
        (k : ℝ) * z * (1 - z))
  | 0 => by simp [martDiff, runNoisyVirtualAdv, noiseProb, h0 i]
  | k + 1 => by
    have ih := martDiff_moments strat theta N initSt h0 z i k
    have hstep_diff : ∀ (ξ₀ : Fin k → Bool),
        let prev := runNoisyVirtualAdv strat theta N initSt k ξ₀
        let b' := (virtualAdvStep theta (N - k) prev.2 (strat prev.1)).1
        let M₀ := martDiff strat theta N initSt z i k ξ₀
        let v := decide (strat prev.1 i ≠ b')
        martDiff strat theta N initSt z i (k + 1) (Fin.snoc ξ₀ false) =
          M₀ + (if v then z else -z) ∧
        martDiff strat theta N initSt z i (k + 1) (Fin.snoc ξ₀ true) =
          M₀ + (if v then -(1 - z) else 1 - z) := by
      intro ξ₀
      unfold martDiff
      simp only [runNoisyVirtualAdv, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
      rw [mismatchCount_append_singleton, mismatchCount_append_singleton,
        virtualAdvStep_counts]
      set prev := runNoisyVirtualAdv strat theta N initSt k ξ₀
      set b' := (virtualAdvStep theta (N - k) prev.2 (strat prev.1)).1
      constructor <;> (cases hq : strat prev.1 i <;> cases hb' : b' <;> simp <;> ring)
    constructor
    · rw [sum_fin_succ_bool]
      have hterm : ∀ ξ₀ : Fin k → Bool,
          noiseProb z (k + 1) (Fin.snoc ξ₀ false) *
            martDiff strat theta N initSt z i (k + 1) (Fin.snoc ξ₀ false) +
          noiseProb z (k + 1) (Fin.snoc ξ₀ true) *
            martDiff strat theta N initSt z i (k + 1) (Fin.snoc ξ₀ true) =
          noiseProb z k ξ₀ * martDiff strat theta N initSt z i k ξ₀ := by
        intro ξ₀
        rcases hstep_diff ξ₀ with ⟨hF, hT⟩
        rw [hF, hT]
        simp only [noiseProb, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> ring
      simp_rw [hterm]
      exact ih.1
    · rw [sum_fin_succ_bool]
      have hterm : ∀ ξ₀ : Fin k → Bool,
          noiseProb z (k + 1) (Fin.snoc ξ₀ false) *
            (martDiff strat theta N initSt z i (k + 1) (Fin.snoc ξ₀ false)) ^ 2 +
          noiseProb z (k + 1) (Fin.snoc ξ₀ true) *
            (martDiff strat theta N initSt z i (k + 1) (Fin.snoc ξ₀ true)) ^ 2 =
          noiseProb z k ξ₀ * (martDiff strat theta N initSt z i k ξ₀) ^ 2 +
            noiseProb z k ξ₀ * (z * (1 - z)) := by
        intro ξ₀
        rcases hstep_diff ξ₀ with ⟨hF, hT⟩
        rw [hF, hT]
        simp only [noiseProb, Fin.init_snoc, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, sum_noiseProb, one_mul, ih.2]
      push_cast; ring

/-- `(L+1)`-th smallest mismatch count inside a subset `S0` of size `≥ L + 1`. -/
def kthMismatchIn {m : ℕ} (strat : FeedbackStrategy m) (S0 : Finset (Fin m))
    (L : ℕ) (hL : L < S0.card) (ys : List Bool) : ℕ :=
  let l := S0.sort (mismatchLe strat ys)
  mismatchCount strat ys (l[L]'(by rw [Finset.length_sort]; exact hL))

lemma exists_missed_le_kthMismatchIn {m : ℕ} (strat : FeedbackStrategy m)
    (S0 : Finset (Fin m)) (L : ℕ) (hL : L < S0.card)
    (dec : ListDecoder m) (ys : List Bool) (hdec : (dec ys).card ≤ L) :
    ∃ i ∈ S0, i ∉ dec ys ∧ mismatchCount strat ys i ≤ kthMismatchIn strat S0 L hL ys := by
  set l := S0.sort (mismatchLe strat ys)
  have hlen : l.length = S0.card := Finset.length_sort _
  have hnodup : l.Nodup := Finset.sort_nodup _ _
  have hsorted : l.Pairwise (mismatchLe strat ys) := Finset.pairwise_sort _ _
  let top : Finset (Fin m) := (l.take (L + 1)).toFinset
  have htop_card : top.card = L + 1 := by
    rw [List.toFinset_card_of_nodup hnodup.take, List.length_take, Nat.min_eq_left (by omega)]
  have hnot_sub : ¬ top ⊆ dec ys := by
    intro hsub
    have := Finset.card_le_card hsub
    omega
  rw [Finset.not_subset] at hnot_sub
  rcases hnot_sub with ⟨i, hi_top, hi_not⟩
  rw [List.mem_toFinset, List.mem_iff_getElem] at hi_top
  rcases hi_top with ⟨k, hk, hki⟩
  have hk_lt : k < L + 1 := by rw [List.length_take] at hk; exact (Nat.lt_min.1 hk).1
  have hk_len : k < l.length := by omega
  have hki' : l[k]'hk_len = i := by simpa [List.getElem_take] using hki
  have hi_S0 : i ∈ S0 := (Finset.mem_sort _).1 (by rw [← hki']; exact List.getElem_mem hk_len)
  refine ⟨i, hi_S0, hi_not, ?_⟩
  unfold kthMismatchIn
  by_cases hkL : k = L
  · subst hkL
    change mismatchCount strat ys i ≤ mismatchCount strat ys (l[k]'(by omega))
    rw [hki']
  · have hrel := (List.pairwise_iff_getElem.1 hsorted) k L hk_len (by omega) (by omega)
    rw [hki'] at hrel
    rcases hrel with h | ⟨h, _⟩
    · exact Nat.le_of_lt h
    · exact le_of_eq h

lemma kthMismatchIn_le_of_card_ge {m : ℕ} (strat : FeedbackStrategy m)
    (S0 : Finset (Fin m)) (L : ℕ) (hL : L < S0.card) (ys : List Bool) {M : ℝ}
    (hcard : L + 1 ≤ (S0.filter fun i => (mismatchCount strat ys i : ℝ) ≤ M).card) :
    (kthMismatchIn strat S0 L hL ys : ℝ) ≤ M := by
  by_contra hgt
  push Not at hgt
  set l := S0.sort (mismatchLe strat ys)
  have hlen : l.length = S0.card := Finset.length_sort _
  have hsorted : l.Pairwise (mismatchLe strat ys) := Finset.pairwise_sort _ _
  have hsub : (S0.filter fun i => (mismatchCount strat ys i : ℝ) ≤ M) ⊆ (l.take L).toFinset := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [List.mem_toFinset]
    have hmem : i ∈ l := (Finset.mem_sort _).2 hi.1
    rcases List.mem_iff_getElem.1 hmem with ⟨k, hk, hki⟩
    have hk_lt_L : k < L := by
      by_contra hge
      push Not at hge
      have hmc : kthMismatchIn strat S0 L hL ys ≤ mismatchCount strat ys i := by
        unfold kthMismatchIn
        by_cases hkeq : k = L
        · subst hkeq
          change mismatchCount strat ys (l[k]'(by omega)) ≤ mismatchCount strat ys i
          rw [hki]
        · have hrel := (List.pairwise_iff_getElem.1 hsorted) L k (by omega) hk (by omega)
          rw [hki] at hrel
          rcases hrel with h | ⟨h, _⟩
          · exact Nat.le_of_lt h
          · exact le_of_eq h
      have hmcR : (kthMismatchIn strat S0 L hL ys : ℝ) ≤ (mismatchCount strat ys i : ℝ) := by
        exact_mod_cast hmc
      linarith [hi.2]
    rw [List.mem_iff_getElem]
    refine ⟨k, ?_, ?_⟩
    · rw [List.length_take]; exact Nat.lt_min.2 ⟨hk_lt_L, hk⟩
    · rw [List.getElem_take]; exact hki
  have hle := Finset.card_le_card hsub
  have htake : ((l.take L).toFinset).card ≤ L :=
    le_trans (List.toFinset_card_le _) (List.length_take_le L l)
  omega

/-- **Theorem (Matching `BSC(p)` List-Decoding Converse for all `L ≥ 1`).**
For any `m ≥ 2^(L+1) - 1`, `N ≥ 1`, `p ∈ (0, 1/2)`, any deterministic strategy
`strat`, and any `L`-list decoder `dec`, there exists a message `i : Fin m` whose
`BSC(p)` miss probability is at least
`(1/W) * exp(-2 θ (√(W N) + 1)) * (p^ρ_L (1-p)^(1-ρ_L) + p^(1-ρ_L) (1-p)^ρ_L)^N`. -/
theorem bsc_list_decoding_converse {L m N : ℕ} (hm : totalWeight L ≤ m)
    {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (strat : FeedbackStrategy m) (dec : ListDecoder m)
    (hdec : ∀ ys, ys.length = N → (dec ys).card ≤ L) :
    ∃ i : Fin m,
      (1 / (totalWeight L : ℝ)) *
        Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
        (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
          p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N ≤
      bscMissProb (N := N) strat dec p i := by
  have hp1 : p < 1 := by linarith
  have hq0 : 0 < 1 - p := by linarith
  have hθ : 0 < bscTheta p := bscTheta_pos hp0 hp
  have hWpos : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
  have hcard_univ : 2 ^ (L + 1) - 1 ≤ (Finset.univ : Finset (Fin m)).card := by
    simpa [totalWeight] using hm
  rcases Finset.exists_subset_card_eq hcard_univ with ⟨S0, _, hS0⟩
  have hS0_W : S0.card = totalWeight L := hS0
  have hL_lt_S0 : L < S0.card := by
    have := succ_le_two_pow_succ_sub_one L; omega
  have hS0_ne : S0.Nonempty := Finset.card_pos.1 (by omega)
  -- Step 1: Lower bound average miss probability over `S0` by `((1-p)^N / W) ∑_y exp(-2θ f(y))`
  let f : List Bool → ℕ := fun ys => kthMismatchIn strat S0 L hL_lt_S0 ys
  have havg_ge :
      ((1 - p) ^ N / (totalWeight L : ℝ)) *
        ∑ y : Fin N → Bool, Real.exp (-2 * bscTheta p * (f (List.ofFn y) : ℝ)) ≤
      (∑ i ∈ S0, bscMissProb (N := N) strat dec p i) / (totalWeight L : ℝ) := by
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hWpos.le
    unfold bscMissProb
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rcases exists_missed_le_kthMismatchIn strat S0 L hL_lt_S0 dec (List.ofFn y)
      (hdec (List.ofFn y) List.length_ofFn) with ⟨i₀, hi₀_S0, hi₀_not, hi₀_le⟩
    have hsingle :
        (if i₀ ∉ dec (List.ofFn y) then bscTranscriptProb strat p i₀ y else 0) ≤
          ∑ i ∈ S0, (if i ∉ dec (List.ofFn y) then bscTranscriptProb strat p i y else 0) :=
      Finset.single_le_sum (f :=
          fun i => if i ∉ dec (List.ofFn y) then bscTranscriptProb strat p i y else 0)
        (fun i _ => by
          by_cases hmem : i ∉ dec (List.ofFn y)
          · simp only [hmem]
            exact bscTranscriptProb_nonneg strat hp0.le hp1.le i y
          · simp only [hmem, ↓reduceIte]; exact le_rfl) hi₀_S0
    simp only [hi₀_not] at hsingle
    rw [bscTranscriptProb_eq_exp_mismatch strat hp0 hp1 i₀ y] at hsingle
    have hexp_le :
        Real.exp (-2 * bscTheta p * (f (List.ofFn y) : ℝ)) ≤
          Real.exp (-2 * bscTheta p * (mismatchCount strat (List.ofFn y) i₀ : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      have hleR : (mismatchCount strat (List.ofFn y) i₀ : ℝ) ≤ (f (List.ofFn y) : ℝ) := by
        exact_mod_cast hi₀_le
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left hexp_le (pow_nonneg hq0.le N)) hsingle
  -- Step 2: Set optimal auxiliary flip probability `z* ∈ (0, 1/2)`
  set lam : ℝ := 2 * bscTheta p * (1 - 2 * optRadius L)
  have h1sub2ρ : 0 < 1 - 2 * optRadius L := by linarith [optRadius_lt_half L]
  have hlam : 0 < lam := by positivity
  set z : ℝ := Real.exp (-lam) / (1 + Real.exp (-lam))
  have hz0 : 0 < z := div_pos (Real.exp_pos _) (by positivity)
  have hz_half : z < 1 / 2 := by
    simp only [z]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hexp_lt1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hz1 : z < 1 := by linarith
  have h1z : 0 < 1 - z := by linarith
  -- Step 3: Inject `ξ : Fin N → Bool` into `Fin N → Bool` via `runNoisyVirtualAdv`
  set theta : ℤ := ⌈optRadius L * (N : ℝ)⌉
  set initSt := initVirtualAdv S0 L
  have hinit_inv : VirtualAdvInv S0 L theta N initSt := initVirtualAdv_inv hS0
  let mapY : (Fin N → Bool) → (Fin N → Bool) := fun ξ =>
    fun t => (runNoisyVirtualAdv strat theta N initSt N ξ).1[t.val]'(by
      rw [runNoisyVirtualAdv_len]; exact t.isLt)
  have hmapY_ofFn : ∀ ξ : Fin N → Bool,
      List.ofFn (mapY ξ) = (runNoisyVirtualAdv strat theta N initSt N ξ).1 := by
    intro ξ
    apply List.ext_getElem
    · simp [runNoisyVirtualAdv_len]
    · intro k h1 h2
      simp [mapY]
  have hmapY_inj : Function.Injective mapY := by
    intro ξ₁ ξ₂ h
    apply runNoisyVirtualAdv_inj strat theta N initSt N
    dsimp only
    rw [← hmapY_ofFn ξ₁, ← hmapY_ofFn ξ₂, h]
  have hsum_inj :
      ∑ ξ : Fin N → Bool, Real.exp (-2 * bscTheta p *
          (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ)) ≤
        ∑ y : Fin N → Bool, Real.exp (-2 * bscTheta p * (f (List.ofFn y) : ℝ)) := by
    calc
      ∑ ξ : Fin N → Bool,
          Real.exp (-2 * bscTheta p * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ))
        = ∑ ξ : Fin N → Bool, Real.exp (-2 * bscTheta p * (f (List.ofFn (mapY ξ)) : ℝ)) := by
          refine Finset.sum_congr rfl fun ξ _ => by rw [hmapY_ofFn ξ]
      _ = ∑ y ∈ Finset.univ.image mapY, Real.exp (-2 * bscTheta p * (f (List.ofFn y) : ℝ)) := by
          rw [Finset.sum_image (fun a _ b _ h => hmapY_inj h)]
      _ ≤ ∑ y : Fin N → Bool, Real.exp (-2 * bscTheta p * (f (List.ofFn y) : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun y => (Real.exp_pos _).le
  -- Step 4: Apply Gibbs / Jensen inequality under `noiseProb z N`
  have hgibbs :
      Real.exp ((N : ℝ) * (-z * Real.log z - (1 - z) * Real.log (1 - z)) -
          2 * bscTheta p * ∑ ξ : Fin N → Bool,
            noiseProb z N ξ * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ)) ≤
      ∑ ξ : Fin N → Bool,
        Real.exp (-2 * bscTheta p * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ)) := by
    have hj := convexOn_exp.map_sum_le
      (t := Finset.univ)
      (w := fun ξ : Fin N → Bool => noiseProb z N ξ)
      (p := fun ξ : Fin N → Bool =>
        -2 * bscTheta p * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ) -
          Real.log (noiseProb z N ξ))
      (fun ξ _ => (noiseProb_pos hz0 hz1 N ξ).le)
      (sum_noiseProb z N)
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at hj
    have hrhs_eq :
        ∑ ξ : Fin N → Bool, noiseProb z N ξ *
          Real.exp (-2 * bscTheta p * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ) -
            Real.log (noiseProb z N ξ)) =
        ∑ ξ : Fin N → Bool,
          Real.exp (-2 * bscTheta p * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ)) := by
      refine Finset.sum_congr rfl fun ξ _ => ?_
      have hq := noiseProb_pos hz0 hz1 N ξ
      rw [Real.exp_sub, Real.exp_log hq, mul_div_cancel₀ _ hq.ne']
    have hlhs_eq :
        ∑ ξ : Fin N → Bool, noiseProb z N ξ *
          (-2 * bscTheta p * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ) -
            Real.log (noiseProb z N ξ)) =
        (N : ℝ) * (-z * Real.log z - (1 - z) * Real.log (1 - z)) -
          2 * bscTheta p * ∑ ξ : Fin N → Bool,
            noiseProb z N ξ * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ) := by
      have hsplit :
          ∑ ξ : Fin N → Bool, noiseProb z N ξ *
            (-2 * bscTheta p * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ) -
              Real.log (noiseProb z N ξ)) =
          (-2 * bscTheta p) * (∑ ξ : Fin N → Bool,
            noiseProb z N ξ * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ)) -
          ∑ ξ : Fin N → Bool, noiseProb z N ξ * Real.log (noiseProb z N ξ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun ξ _ => by ring
      rw [hsplit]
      have hent := neg_sum_noiseProb_log hz0 hz1 N
      linarith
    rw [hrhs_eq, hlhs_eq] at hj
    exact hj
  -- Step 5: Bound `E_Q[f]` via virtual adversary invariant + martingale second moment
  let maxErr : (Fin N → Bool) → ℝ := fun ξ =>
    S0.sup' hS0_ne fun i => |martDiff strat theta N initSt z i N ξ|
  have hf_pointwise : ∀ ξ : Fin N → Bool,
      (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ) ≤
        z * (N : ℝ) + (1 - 2 * z) * (optRadius L * (N : ℝ) + 1) + maxErr ξ := by
    intro ξ
    have hinvN : VirtualAdvInv S0 L theta 0 (runNoisyVirtualAdv strat theta N initSt N ξ).2 := by
      have h := runNoisyVirtualAdv_inv strat hinit_inv N le_rfl ξ
      simpa using h
    have hfin := virtualAdvInv_final_card hinvN
    have htheta_le : (theta : ℝ) ≤ optRadius L * (N : ℝ) + 1 := by
      exact le_of_lt (Int.ceil_lt_add_one _)
    have hsub :
        (S0.filter fun i => ((runNoisyVirtualAdv strat theta N initSt N ξ).2.counts i : ℤ) ≤
            theta) ⊆
        (S0.filter fun i => (mismatchCount strat
            (runNoisyVirtualAdv strat theta N initSt N ξ).1 i : ℝ) ≤
          z * (N : ℝ) + (1 - 2 * z) * (optRadius L * (N : ℝ) + 1) + maxErr ξ) := by
      intro i hi
      rw [Finset.mem_filter] at hi ⊢
      refine ⟨hi.1, ?_⟩
      have hci : ((runNoisyVirtualAdv strat theta N initSt N ξ).2.counts i : ℝ) ≤ (theta : ℝ) := by
        exact_mod_cast hi.2
      have herr : |martDiff strat theta N initSt z i N ξ| ≤ maxErr ξ :=
        Finset.le_sup' (fun j => |martDiff strat theta N initSt z j N ξ|) hi.1
      have hm_le : martDiff strat theta N initSt z i N ξ ≤ maxErr ξ := le_trans (le_abs_self _) herr
      unfold martDiff at hm_le
      have h12z : 0 ≤ 1 - 2 * z := by linarith
      nlinarith
    exact kthMismatchIn_le_of_card_ge strat S0 L hL_lt_S0 _ (le_trans hfin
        (Finset.card_le_card hsub))
  have hmaxErr_exp :
      ∑ ξ : Fin N → Bool, noiseProb z N ξ * maxErr ξ ≤
        Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) := by
    have hmax_nn : ∀ ξ, 0 ≤ maxErr ξ := by
      intro ξ
      rcases hS0_ne with ⟨i₀, hi₀⟩
      exact le_trans (abs_nonneg _) (Finset.le_sup'
          (fun j => |martDiff strat theta N initSt z j N ξ|) hi₀)
    have hsum_nn : 0 ≤ ∑ ξ : Fin N → Bool, noiseProb z N ξ * maxErr ξ :=
      Finset.sum_nonneg fun ξ _ => mul_nonneg (noiseProb_pos hz0 hz1 N ξ).le (hmax_nn ξ)
    -- Apply Jensen to `t ↦ t^2` via `convexOn_rpow` (`1 ≤ 2`)
    have hj2_rpow := (convexOn_rpow (by norm_num : (1 : ℝ) ≤ (2 : ℝ))).map_sum_le
      (t := Finset.univ)
      (w := fun ξ : Fin N → Bool => noiseProb z N ξ)
      (p := maxErr)
      (fun ξ _ => (noiseProb_pos hz0 hz1 N ξ).le)
      (sum_noiseProb z N)
      (fun ξ _ => Set.mem_Ici.2 (hmax_nn ξ))
    have hj2 : (∑ ξ : Fin N → Bool, noiseProb z N ξ * maxErr ξ) ^ 2 ≤
        ∑ ξ : Fin N → Bool, noiseProb z N ξ * (maxErr ξ) ^ 2 := by
      simpa only [smul_eq_mul, Real.rpow_two] using hj2_rpow
    have hsq_le_sum : ∀ ξ : Fin N → Bool,
        (maxErr ξ) ^ 2 ≤ ∑ i ∈ S0, (martDiff strat theta N initSt z i N ξ) ^ 2 := by
      intro ξ
      rcases Finset.exists_mem_eq_sup' hS0_ne
        (fun i => |martDiff strat theta N initSt z i N ξ|) with ⟨i₀, hi₀, hmeq⟩
      have h1 : (maxErr ξ) ^ 2 = (martDiff strat theta N initSt z i₀ N ξ) ^ 2 := by
        change (S0.sup' hS0_ne fun i => |martDiff strat theta N initSt z i N ξ|) ^ 2 = _
        rw [hmeq, sq_abs]
      rw [h1]
      exact Finset.single_le_sum (f := fun i => (martDiff strat theta N initSt z i N ξ) ^ 2)
        (fun i _ => sq_nonneg _) hi₀
    have hvar_sum :
        ∑ ξ : Fin N → Bool, noiseProb z N ξ * (maxErr ξ) ^ 2 ≤
          (totalWeight L : ℝ) * (N : ℝ) := by
      calc
        ∑ ξ : Fin N → Bool, noiseProb z N ξ * (maxErr ξ) ^ 2
          ≤ ∑ ξ : Fin N → Bool,
              noiseProb z N ξ * ∑ i ∈ S0, (martDiff strat theta N initSt z i N ξ) ^ 2 :=
            Finset.sum_le_sum fun ξ _ =>
              mul_le_mul_of_nonneg_left (hsq_le_sum ξ) (noiseProb_pos hz0 hz1 N ξ).le
        _ = ∑ i ∈ S0, ∑ ξ : Fin N → Bool,
              noiseProb z N ξ * (martDiff strat theta N initSt z i N ξ) ^ 2 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        _ = ∑ _i ∈ S0, ((N : ℝ) * z * (1 - z)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact (martDiff_moments strat theta N initSt (fun _ => rfl) z i N).2
        _ = (totalWeight L : ℝ) * ((N : ℝ) * z * (1 - z)) := by
            simp [hS0_W]
        _ ≤ (totalWeight L : ℝ) * (N : ℝ) := by
            have hz1z : z * (1 - z) ≤ 1 := by nlinarith
            have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
            have h1 : (N : ℝ) * z * (1 - z) ≤ (N : ℝ) := by
              rw [mul_assoc]
              exact mul_le_of_le_one_right hN0 hz1z
            exact mul_le_mul_of_nonneg_left h1 hWpos.le
    have hsq_final : (∑ ξ : Fin N → Bool, noiseProb z N ξ * maxErr ξ) ^ 2 ≤
        (totalWeight L : ℝ) * (N : ℝ) := by
      simpa using le_trans hj2 hvar_sum
    have := Real.sqrt_le_sqrt hsq_final
    rwa [Real.sqrt_sq hsum_nn] at this
  have hEf_le :
      ∑ ξ : Fin N → Bool, noiseProb z N ξ *
          (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ) ≤
        z * (N : ℝ) + (1 - 2 * z) * optRadius L * (N : ℝ) +
          (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1) := by
    calc
      ∑ ξ : Fin N → Bool, noiseProb z N ξ * (f (runNoisyVirtualAdv strat theta N initSt N ξ).1 : ℝ)
        ≤ ∑ ξ : Fin N → Bool, noiseProb z N ξ *
            (z * (N : ℝ) + (1 - 2 * z) * (optRadius L * (N : ℝ) + 1) + maxErr ξ) :=
          Finset.sum_le_sum fun ξ _ =>
            mul_le_mul_of_nonneg_left (hf_pointwise ξ) (noiseProb_pos hz0 hz1 N ξ).le
      _ = (z * (N : ℝ) + (1 - 2 * z) * (optRadius L * (N : ℝ) + 1)) +
            ∑ ξ : Fin N → Bool, noiseProb z N ξ * maxErr ξ := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_noiseProb, one_mul]
      _ ≤ (z * (N : ℝ) + (1 - 2 * z) * (optRadius L * (N : ℝ) + 1)) +
            Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) := by linarith
      _ ≤ z * (N : ℝ) + (1 - 2 * z) * optRadius L * (N : ℝ) +
            (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1) := by nlinarith
  -- Step 6: Evaluate the optimal `z*` exponent cleanly.
  have hexp_eval :
      (1 - p) ^ N *
        Real.exp ((N : ℝ) * (-z * Real.log z - (1 - z) * Real.log (1 - z) -
          2 * bscTheta p * (z + (1 - 2 * z) * optRadius L))) =
      (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
        p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N := by
    have hsingle :
        (1 - p) * Real.exp (-z * Real.log z - (1 - z) * Real.log (1 - z) -
          2 * bscTheta p * (z + (1 - 2 * z) * optRadius L)) =
        p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
        p ^ (1 - optRadius L) * (1 - p) ^ optRadius L := by
      -- For `z = e^(-lam) / (1 + e^(-lam))`: `-z log z - (1-z) log(1-z) - lam * z = log(1 +
      -- e^(-lam))`.
      have h1z_eq : 1 - z = 1 / (1 + Real.exp (-lam)) := by
        simp only [z]; field_simp [(by positivity : (1 + Real.exp (-lam)) ≠ 0)]; ring
      have hlogz : Real.log z = -lam - Real.log (1 + Real.exp (-lam)) := by
        simp only [z]
        rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
      have hlog1z : Real.log (1 - z) = -Real.log (1 + Real.exp (-lam)) := by
        rw [h1z_eq, Real.log_div one_ne_zero (by positivity), Real.log_one, zero_sub]
      have hopt_val :
          -z * Real.log z - (1 - z) * Real.log (1 - z) -
            2 * bscTheta p * (z + (1 - 2 * z) * optRadius L) =
          Real.log (1 + Real.exp (-lam)) - 2 * bscTheta p * optRadius L := by
        rw [hlogz, hlog1z]
        simp only [lam]
        ring
      rw [hopt_val, Real.exp_sub, Real.exp_log (by positivity)]
      have hlog_inv : Real.log ((1 - p) / p) = -Real.log (p / (1 - p)) := by
        rw [← Real.log_inv, inv_div]
      have h2θ : Real.exp (-(2 * bscTheta p * optRadius L)) = (p / (1 - p)) ^ optRadius L := by
        unfold bscTheta
        have harg : -(2 * (Real.log ((1 - p) / p) / 2) * optRadius L) =
            Real.log (p / (1 - p)) * optRadius L := by
          rw [hlog_inv]; ring
        rw [harg, ← Real.rpow_def_of_pos (div_pos hp0 hq0)]
      have hexp_lam : Real.exp (-lam) = (p / (1 - p)) ^ (1 - 2 * optRadius L) := by
        simp only [lam, bscTheta]
        have harg : -(2 * (Real.log ((1 - p) / p) / 2) * (1 - 2 * optRadius L)) =
            Real.log (p / (1 - p)) * (1 - 2 * optRadius L) := by
          rw [hlog_inv]; ring
        rw [harg, ← Real.rpow_def_of_pos (div_pos hp0 hq0)]
      have hdiv_exp : (1 + Real.exp (-lam)) / Real.exp (2 * bscTheta p * optRadius L) =
          (1 + Real.exp (-lam)) * Real.exp (-(2 * bscTheta p * optRadius L)) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]
      rw [hdiv_exp, h2θ, hexp_lam]
      have hterm1 : (1 - p) * (p / (1 - p)) ^ optRadius L =
          p ^ optRadius L * (1 - p) ^ (1 - optRadius L) := by
        rw [Real.div_rpow hp0.le hq0.le]
        have h1 : (1 - p) / (1 - p) ^ optRadius L = (1 - p) ^ (1 - optRadius L) := by
          rw [Real.rpow_sub hq0, Real.rpow_one]
        calc
          (1 - p) * (p ^ optRadius L / (1 - p) ^ optRadius L)
            = p ^ optRadius L * ((1 - p) / (1 - p) ^ optRadius L) := by ring
          _ = p ^ optRadius L * (1 - p) ^ (1 - optRadius L) := by rw [h1]
      have hterm2 : (1 - p) * ((p / (1 - p)) ^ (1 - 2 * optRadius L) *
          (p / (1 - p)) ^ optRadius L) =
          p ^ (1 - optRadius L) * (1 - p) ^ optRadius L := by
        rw [← Real.rpow_add (div_pos hp0 hq0)]
        have hexp_eq : 1 - 2 * optRadius L + optRadius L = 1 - optRadius L := by ring
        rw [hexp_eq, Real.div_rpow hp0.le hq0.le]
        have h1 : (1 - p) / (1 - p) ^ (1 - optRadius L) = (1 - p) ^ optRadius L := by
          rw [Real.rpow_sub hq0, Real.rpow_one]
          field_simp [hq0.ne', (Real.rpow_pos_of_pos hq0 (optRadius L)).ne']
        calc
          (1 - p) * (p ^ (1 - optRadius L) / (1 - p) ^ (1 - optRadius L))
            = p ^ (1 - optRadius L) * ((1 - p) / (1 - p) ^ (1 - optRadius L)) := by ring
          _ = p ^ (1 - optRadius L) * (1 - p) ^ optRadius L := by rw [h1]
      calc
        (1 - p) * ((1 + (p / (1 - p)) ^ (1 - 2 * optRadius L)) * (p / (1 - p)) ^ optRadius L)
          = (1 - p) * (p / (1 - p)) ^ optRadius L +
            (1 - p) * ((p / (1 - p)) ^ (1 - 2 * optRadius L) * (p / (1 -
                p)) ^ optRadius L) := by ring
        _ = p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
            p ^ (1 - optRadius L) * (1 - p) ^ optRadius L := by rw [hterm1, hterm2]
    rw [← hsingle, mul_pow, ← Real.exp_nat_mul]
  -- Step 7: Combine average bound and extract worst-case message `i ∈ S0`
  have havg_final :
      (1 / (totalWeight L : ℝ)) *
        Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
        (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
          p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N ≤
      (∑ i ∈ S0, bscMissProb (N := N) strat dec p i) / (totalWeight L : ℝ) := by
    have hchain :
        Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
          Real.exp ((N : ℝ) * (-z * Real.log z - (1 - z) * Real.log (1 - z) -
            2 * bscTheta p * (z + (1 - 2 * z) * optRadius L))) ≤
        ∑ y : Fin N → Bool, Real.exp (-2 * bscTheta p * (f (List.ofFn y) : ℝ)) := by
      refine le_trans ?_ (le_trans hgibbs hsum_inj)
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hchain (div_nonneg (pow_nonneg hq0.le N) hWpos.le)
    refine le_trans ?_ (le_trans hmul havg_ge)
    rw [← hexp_eval]
    have heq :
        (1 / (totalWeight L : ℝ)) *
          Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
          ((1 - p) ^ N *
            Real.exp ((N : ℝ) * (-z * Real.log z - (1 - z) * Real.log (1 - z) -
              2 * bscTheta p * (z + (1 - 2 * z) * optRadius L)))) =
        (1 - p) ^ N / (totalWeight L : ℝ) *
          (Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
            Real.exp ((N : ℝ) * (-z * Real.log z - (1 - z) * Real.log (1 - z) -
              2 * bscTheta p * (z + (1 - 2 * z) * optRadius L)))) := by
      ring
    exact le_of_eq heq
  -- By averaging over `S0`, some `i ∈ S0` attains at least the average.
  by_contra hlt
  push Not at hlt
  have hsum_lt :
      ∑ i ∈ S0, bscMissProb (N := N) strat dec p i <
        (totalWeight L : ℝ) *
          ((1 / (totalWeight L : ℝ)) *
            Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
            (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
              p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N) := by
    have hconst :
        (totalWeight L : ℝ) *
          ((1 / (totalWeight L : ℝ)) *
            Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
            (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
              p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N) =
        ∑ _i ∈ S0,
          ((1 / (totalWeight L : ℝ)) *
            Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
            (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
              p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N) := by
      simp [hS0_W]
    rw [hconst]
    exact Finset.sum_lt_sum_of_nonempty hS0_ne (fun i _ => hlt i)
  have hdiv_lt :
      (∑ i ∈ S0, bscMissProb (N := N) strat dec p i) / (totalWeight L : ℝ) <
        (1 / (totalWeight L : ℝ)) *
          Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
          (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
            p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N := by
    rw [div_lt_iff₀ hWpos]; linarith
  linarith

end FeedbackListDecoding
