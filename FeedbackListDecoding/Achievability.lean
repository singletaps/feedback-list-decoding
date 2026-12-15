module

public import FeedbackListDecoding.Potential

/-!
# Achievability Theorems for Binary Feedback List Decoding (All `L ≥ 1`)

This file proves:
1. `fixedAlpha_mismatch_lower_bound`: exact finite-blocklength mismatch bound
   for fixed inverse temperature `α > 0`.
2. `positive_rate_list_decoding`: positive-rate achievability for every fixed
   list size `L ≥ 1`, every adversarial error fraction `0 ≤ e < ρ_L`, and every
   rate `0 < R < D_KL(Bern(e) ‖ Bern(ρ_L))`, with explicit minimum-mismatch
   `L`-list decoding.
3. `anytime_prefix_bound`: a single horizon-independent deterministic strategy
   achieving `c_(L+1)(t) ≥ ρ_L * t - √(t * log m)` simultaneously for all
   prefixes `t ≥ 1`.
-/

@[expose] public section

namespace FeedbackListDecoding

/-! ### 1. General Schedule-Based Peeling-Greedy Feedback Strategy -/

/-- Centered state after chronological transcript `ys` (passed reversed as `ys.reverse`)
under the peeling-greedy strategy with scale schedule `β_sched : ℕ → ℝ`. -/
noncomputable def scheduleStateRev {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m)
    (β_sched : ℕ → ℝ) : List Bool → (Fin m → ℝ)
  | [] => fun _ => 0
  | b :: revPrefix =>
    let x := scheduleStateRev L hm β_sched revPrefix
    let s := peelingSign L hm (β_sched revPrefix.length) x
    fun i => x i + signVal b * signVal (s i)

/-- Deterministic peeling-greedy feedback strategy with round-dependent scale `β_sched t`. -/
noncomputable def scheduleStrategy {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m)
    (β_sched : ℕ → ℝ) : FeedbackStrategy m :=
  fun ys => peelingSign L hm (β_sched ys.length) (scheduleStateRev L hm β_sched ys.reverse)

lemma scheduleStateRev_eq_centeredState {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m)
    (β_sched : ℕ → ℝ) (ys : List Bool) :
    scheduleStateRev L hm β_sched ys.reverse =
      centeredState (scheduleStrategy L hm β_sched) ys := by
  induction ys using List.reverseRecOn with
  | nil =>
    funext i
    simp [scheduleStateRev, centeredState]
  | append_singleton ys b ih =>
    funext i
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    simp only [scheduleStateRev, ih, List.length_reverse]
    rw [centeredState_append_singleton]
    simp [scheduleStrategy, ih]

lemma scheduleStrategy_eq_peelingSign {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m)
    (β_sched : ℕ → ℝ) (ys : List Bool) :
    scheduleStrategy L hm β_sched ys =
      peelingSign L hm (β_sched ys.length) (centeredState (scheduleStrategy L hm β_sched) ys) := by
  change peelingSign L hm (β_sched ys.length) (scheduleStateRev L hm β_sched ys.reverse) = _
  rw [scheduleStateRev_eq_centeredState]

lemma centeredState_scheduleStrategy_append {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m)
    (β_sched : ℕ → ℝ) (ys : List Bool) (b : Bool) :
    centeredState (scheduleStrategy L hm β_sched) (ys ++ [b]) =
      fun i => centeredState (scheduleStrategy L hm β_sched) ys i +
        signVal b * signVal (peelingSign L hm (β_sched ys.length)
          (centeredState (scheduleStrategy L hm β_sched) ys) i) := by
  funext i
  rw [centeredState_append_singleton, scheduleStrategy_eq_peelingSign]

/-! ### 2. Fixed-α Strategy and Positive-Rate List Decoding -/

/-- Fixed-inverse-temperature (`α > 0`, `β = 1/α`) deterministic feedback strategy. -/
noncomputable def fixedAlphaStrategy {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (α : ℝ) :
    FeedbackStrategy m :=
  scheduleStrategy L hm (fun _ => 1 / α)

lemma cosh_add_inv_W_sinh_eq (L : ℕ) (α : ℝ) :
    Real.cosh α + (1 / (totalWeight L : ℝ)) * Real.sinh α =
      Real.exp α * (1 - optRadius L + optRadius L * Real.exp (-2 * α)) := by
  have hW : (totalWeight L : ℝ) ≠ 0 := by exact_mod_cast (totalWeight_pos L).ne'
  rw [one_sub_optRadius, optRadius_eq_half_sub, Real.cosh_eq, Real.sinh_eq]
  have hexp : Real.exp α * Real.exp (-2 * α) = Real.exp (-α) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (Real.exp α + Real.exp (-α)) / 2 + 1 / (totalWeight L : ℝ) * ((Real.exp α - Real.exp (-α)) / 2)
      = ((totalWeight L : ℝ) + 1) / (2 * (totalWeight L : ℝ)) * Real.exp α +
        ((totalWeight L : ℝ) - 1) / (2 * (totalWeight L : ℝ)) * Real.exp (-α) := by
        field_simp [hW]; ring
    _ = ((totalWeight L : ℝ) + 1) / (2 * (totalWeight L : ℝ)) * Real.exp α +
        ((totalWeight L : ℝ) - 1) / (2 * (totalWeight L :
            ℝ)) * (Real.exp α * Real.exp (-2 * α)) := by
        rw [hexp]
    _ = Real.exp α * (((totalWeight L : ℝ) + 1) / (2 * (totalWeight L : ℝ)) +
        ((totalWeight L : ℝ) - 1) / (2 * (totalWeight L : ℝ)) * Real.exp (-2 * α)) := by
        ring

lemma fixedAlpha_smoothPot_le {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {α : ℝ} (hα : 0 < α)
    (ys : List Bool) :
    smoothPot L (1 / α) (centeredState (fixedAlphaStrategy L hm α) ys) ≤
      (ys.length : ℝ) * ((totalWeight L : ℝ) / α) *
        (α + Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α))) := by
  have hβ : 0 < 1 / α := by positivity
  have hWpos : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
  induction ys using List.reverseRecOn with
  | nil =>
    have h0 : centeredState (fixedAlphaStrategy L hm α) [] = fun _ => 0 := by
      funext i; exact centeredState_nil _ i
    rw [h0]
    simp only [List.length_nil, Nat.cast_zero, zero_mul]
    exact smoothPot_zero_le_zero L hm hβ
  | append_singleton ys b ih =>
    unfold fixedAlphaStrategy at ih ⊢
    rw [centeredState_scheduleStrategy_append]
    set x := centeredState (scheduleStrategy L hm (fun _ => 1 / α)) ys
    set s := peelingSign L hm (1 / α) x
    set δ := peelingDelta L hm (1 / α) x
    have hone := smoothPot_step_exact L hm hβ x b
    have h1β : (1 : ℝ) / (1 / α) = α := one_div_one_div α
    rw [h1β] at hone
    have hδ_le : signVal b * δ ≤ 1 := by
      have h1 : |signVal b * δ| ≤ 1 := by
        rw [abs_mul, abs_signVal, one_mul]
        exact abs_peelingDelta_le_one L hm hβ x
      exact (abs_le.1 h1).2
    have hsinh_nn : 0 ≤ Real.sinh α := sinh_nonneg_of_nonneg hα.le
    have harg_le :
        Real.cosh α + (signVal b * δ / (totalWeight L : ℝ)) * Real.sinh α ≤
          Real.cosh α + (1 / (totalWeight L : ℝ)) * Real.sinh α := by
      have hdiv : signVal b * δ / (totalWeight L : ℝ) ≤ 1 / (totalWeight L : ℝ) :=
        div_le_div_of_nonneg_right hδ_le hWpos.le
      nlinarith
    have harg_pos :
        0 < Real.cosh α + (signVal b * δ / (totalWeight L : ℝ)) * Real.sinh α := by
      have h1 : |signVal b * δ / (totalWeight L : ℝ)| ≤ 1 := by
        rw [abs_div, abs_mul, abs_signVal, one_mul, abs_of_pos hWpos, div_le_one hWpos]
        have hδ := abs_peelingDelta_le_one L hm hβ x
        have hW1 : (1 : ℝ) ≤ (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
        linarith
      have hneg : -Real.sinh α ≤ (signVal b * δ / (totalWeight L : ℝ)) * Real.sinh α := by
        have := (abs_le.1 h1).1; nlinarith
      have hcs : Real.cosh α - Real.sinh α = Real.exp (-α) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      have hexp : 0 < Real.exp (-α) := Real.exp_pos _
      linarith
    have hlog_le :
        Real.log (Real.cosh α + (signVal b * δ / (totalWeight L : ℝ)) * Real.sinh α) ≤
          α + Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) := by
      calc
        Real.log (Real.cosh α + (signVal b * δ / (totalWeight L : ℝ)) * Real.sinh α)
          ≤ Real.log (Real.cosh α + (1 / (totalWeight L : ℝ)) * Real.sinh α) :=
            Real.log_le_log harg_pos harg_le
        _ = Real.log (Real.exp α * (1 - optRadius L + optRadius L * Real.exp (-2 * α))) := by
            rw [cosh_add_inv_W_sinh_eq]
        _ = α + Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) := by
            have hpos2 : 0 < 1 - optRadius L + optRadius L * Real.exp (-2 * α) := by
              have hlt : optRadius L < 1 / 2 := optRadius_lt_half L
              have hnn : 0 ≤ optRadius L := by
                rw [optRadius_eq_half_sub]
                have hW1 : (1 : ℝ) ≤ (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
                exact div_nonneg (by linarith) (by positivity)
              have hexp_pos : 0 < Real.exp (-2 * α) := Real.exp_pos _
              nlinarith
            rw [Real.log_mul (Real.exp_pos α).ne' hpos2.ne', Real.log_exp]
    have hWα : (totalWeight L : ℝ) * (1 / α) = (totalWeight L : ℝ) / α := by ring
    have hstep_le :
        smoothPot L (1 / α) (fun i => x i + signVal b * signVal (s i)) - smoothPot L (1 / α) x ≤
          ((totalWeight L : ℝ) / α) *
            (α + Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α))) := by
      rw [hWα] at hone
      exact le_trans hone (mul_le_mul_of_nonneg_left hlog_le (by positivity))
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith

/-- **Theorem (Finite-Blocklength Mismatch Bound for Fixed `α > 0`).**
At most `L` messages have mismatch count strictly below
`(-N * log(1 - ρ_L + ρ_L * exp(-2α)) - log m) / (2α)`. -/
theorem fixedAlpha_mismatch_lower_bound {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {α : ℝ} (hα : 0 < α)
    (ys : List Bool) :
    (Finset.univ.filter fun i : Fin m =>
      (mismatchCount (fixedAlphaStrategy L hm α) ys i : ℝ) <
        (-(ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) -
          Real.log (m : ℝ)) / (2 * α)).card ≤ L := by
  set strat := fixedAlphaStrategy L hm α
  set x := centeredState strat ys
  have hβ : 0 < 1 / α := by positivity
  have hWpos : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
  have hpot := fixedAlpha_smoothPot_le L hm hα ys
  have hlow1 := smoothPot_ge_self_sub L hm hβ x
  have hlow2 := totalWeight_mul_kth_le_dyadicOrderPot L hm x
  have hW_x :
      (totalWeight L : ℝ) * sortedDesc x ⟨L, by omega⟩ ≤
        (totalWeight L : ℝ) *
          ((ys.length : ℝ) +
            ((ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) +
              Real.log (m : ℝ)) / α) := by
    have hrew :
        (ys.length : ℝ) * ((totalWeight L : ℝ) / α) *
            (α + Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α))) +
          (totalWeight L : ℝ) * (1 / α) * Real.log (m : ℝ) =
        (totalWeight L : ℝ) *
          ((ys.length : ℝ) +
            ((ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) +
              Real.log (m : ℝ)) / α) := by
      field_simp [hα.ne']; ring
    linarith
  have hxK :
      sortedDesc x ⟨L, by omega⟩ ≤
        (ys.length : ℝ) +
          ((ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) +
            Real.log (m : ℝ)) / α :=
    le_of_mul_le_mul_left hW_x hWpos
  have hcard := card_filter_gt_le_of_sortedDesc_le x L hm hxK
  have hfilt :
      (Finset.univ.filter fun i : Fin m =>
        (mismatchCount strat ys i : ℝ) <
          (-(ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) -
            Real.log (m : ℝ)) / (2 * α)) =
      (Finset.univ.filter fun i : Fin m =>
        (ys.length : ℝ) +
          ((ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) +
            Real.log (m : ℝ)) / α < x i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, centeredState]
    constructor <;> intro h
    · have h2 : 2 * α * (mismatchCount strat ys i : ℝ) <
          -(ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) -
            Real.log (m : ℝ) := by
        rwa [lt_div_iff₀ (by positivity : 0 < 2 * α), mul_comm] at h
      have hdiv := (div_lt_iff₀ hα).2 (show
        ((ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) +
          Real.log (m : ℝ)) < (-2 * (mismatchCount strat ys i : ℝ)) * α by nlinarith)
      linarith
    · rw [lt_div_iff₀ (by positivity : 0 < 2 * α)]
      have hmul := (div_lt_iff₀ hα).1 (show
        ((ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) +
          Real.log (m : ℝ)) / α < -2 * (mismatchCount strat ys i : ℝ) by linarith)
      nlinarith
  rw [hfilt]
  exact hcard

/-- Rate-attainment lemma: for every `0 ≤ e < ρ < 1` and `R < D_KL(Bern(e) ‖ Bern(ρ))`,
there exists `α > 0` such that `R < -2αe - log(1 - ρ + ρ exp(-2α))`. -/
lemma exists_alpha_gt_rate {e ρ R : ℝ} (he0 : 0 ≤ e) (heρ : e < ρ) (hρ1 : ρ < 1)
    (hR : R < klBern e ρ) :
    ∃ α : ℝ, 0 < α ∧ R < -2 * α * e - Real.log (1 - ρ + ρ * Real.exp (-2 * α)) := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt he0 heρ
  by_cases he : e = 0
  · subst he
    have hkl : klBern 0 ρ = -Real.log (1 - ρ) := by
      unfold klBern; simp [Real.log_inv]
    rw [hkl] at hR
    -- Choose `α > 0` large enough that `1 - ρ + ρ exp(-2α) < exp(-R)`
    have hlt : 1 - ρ < Real.exp (-R) := by
      have h1 : Real.log (1 - ρ) < -R := by linarith
      have := Real.exp_lt_exp.2 h1
      rwa [Real.exp_log (by linarith)] at this
    set δ := (Real.exp (-R) - (1 - ρ)) / (2 * ρ)
    have hδ0 : 0 < δ := by positivity
    set α := max 1 (-(Real.log δ) / 2)
    have hα0 : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    refine ⟨α, hα0, ?_⟩
    have hexp_le : Real.exp (-2 * α) ≤ δ := by
      have h2α : Real.log δ ≥ -2 * α := by
        have : -(Real.log δ) / 2 ≤ α := le_max_right _ _
        linarith
      calc
        Real.exp (-2 * α) ≤ Real.exp (Real.log δ) := Real.exp_le_exp.2 h2α
        _ = δ := Real.exp_log hδ0
    have hsum_lt : 1 - ρ + ρ * Real.exp (-2 * α) < Real.exp (-R) := by
      have hρδ : ρ * δ = (Real.exp (-R) - (1 - ρ)) / 2 := by
        simp only [δ]; field_simp [hρ0.ne']
      nlinarith
    have hsum_pos : 0 < 1 - ρ + ρ * Real.exp (-2 * α) := by
      have : 0 < Real.exp (-2 * α) := Real.exp_pos _
      nlinarith
    have hlog_lt := Real.log_lt_log hsum_pos hsum_lt
    rw [Real.log_exp] at hlog_lt
    linarith
  · have he_pos : 0 < e := lt_of_le_of_ne he0 (Ne.symm he)
    have h1e : 0 < 1 - e := by linarith
    have h1ρ : 0 < 1 - ρ := by linarith
    set ratio := ((1 - e) * ρ) / (e * (1 - ρ))
    have hratio_gt1 : 1 < ratio := by
      simp only [ratio]
      rw [one_lt_div (mul_pos he_pos h1ρ)]
      nlinarith
    set α := Real.log ratio / 2
    have hα0 : 0 < α := div_pos (Real.log_pos hratio_gt1) (by norm_num)
    refine ⟨α, hα0, ?_⟩
    have hexp : Real.exp (-2 * α) = (e * (1 - ρ)) / ((1 - e) * ρ) := by
      have harg : -2 * α = Real.log (ratio⁻¹) := by
        simp only [α, Real.log_inv]; ring
      rw [harg, Real.exp_log (inv_pos.2 (lt_trans zero_lt_one hratio_gt1))]
      simp only [ratio, inv_div]
    have hinside : 1 - ρ + ρ * Real.exp (-2 * α) = (1 - ρ) / (1 - e) := by
      rw [hexp]
      field_simp [h1e.ne', hρ0.ne']
      ring
    have heq : -2 * α * e - Real.log (1 - ρ + ρ * Real.exp (-2 * α)) = klBern e ρ := by
      rw [hinside]
      unfold klBern
      have h2α : 2 * α = Real.log (((1 - e) * ρ) / (e * (1 - ρ))) := by
        simp only [α, ratio]; ring
      have hlog1 : Real.log (((1 - e) * ρ) / (e * (1 - ρ))) =
          Real.log ((1 - e) / (1 - ρ)) - Real.log (e / ρ) := by
        have hrew : ((1 - e) * ρ) / (e * (1 - ρ)) = ((1 - e) / (1 - ρ)) / (e / ρ) := by
          field_simp [he_pos.ne', h1e.ne', hρ0.ne', h1ρ.ne']
        rw [hrew, Real.log_div (div_pos h1e h1ρ).ne' (div_pos he_pos hρ0).ne']
      have hlog2 : Real.log ((1 - ρ) / (1 - e)) = -Real.log ((1 - e) / (1 - ρ)) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog2]
      have : -2 * α * e = -(2 * α) * e := by ring
      rw [this, h2α, hlog1]
      ring
    linarith

/-- **Theorem (Positive-Rate `L`-List Decoding up to `ρ_L = (2^L - 1)/(2^(L+1) - 1)`).**
Resolves the open problem of Gupta & Zhang (ITCS 2025, `arXiv:2410.01951`) for all `L ≥ 1`:
for every error fraction `0 ≤ e < ρ_L` and every rate `R < D_KL(Bern(e) ‖ Bern(ρ_L))`,
there exists a fixed `α > 0` such that for all `N ≥ 1` and `m ≥ L + 1` with `log m ≤ R * N`,
the explicit deterministic feedback strategy `fixedAlphaStrategy L hm α` and
minimum-mismatch `L`-list decoder recover every true message suffering at most `e * N`
adversarial bit flips. -/
theorem positive_rate_list_decoding {L : ℕ} (_hL : 1 ≤ L) {e R : ℝ}
    (he0 : 0 ≤ e) (he : e < optRadius L) (hR : R < klBern e (optRadius L)) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (m N : ℕ) (hm : L + 1 ≤ m), 1 ≤ N → Real.log (m : ℝ) ≤ R * (N : ℝ) →
        let strat := fixedAlphaStrategy L hm α
        let dec := minMismatchListDecoder strat L
        (∀ ys, (dec ys).card ≤ L) ∧
        (∀ (ys : List Bool) (i : Fin m), ys.length = N →
          (mismatchCount strat ys i : ℝ) ≤ e * (N : ℝ) →
          i ∈ dec ys) := by
  have hρ1 : optRadius L < 1 := lt_trans (optRadius_lt_half L) (by norm_num)
  rcases exists_alpha_gt_rate he0 he hρ1 hR with ⟨α, hα0, hrate⟩
  refine ⟨α, hα0, fun m N hm hN hlogm => ?_⟩
  set strat := fixedAlphaStrategy L hm α
  set dec := minMismatchListDecoder strat L
  refine ⟨fun ys => card_minMismatchListDecoder_le strat L ys, fun ys i hlen hi => ?_⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hthresh :
      e * (N : ℝ) <
        (-(ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) -
          Real.log (m : ℝ)) / (2 * α) := by
    rw [hlen, lt_div_iff₀ (by positivity : 0 < 2 * α)]
    have hmul : R * (N : ℝ) <
        (-2 * α * e - Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α))) * (N : ℝ) :=
      mul_lt_mul_of_pos_right hrate hNpos
    linarith
  have hsub :
      (Finset.univ.filter fun j : Fin m => (mismatchCount strat ys j : ℝ) ≤ e * (N : ℝ)) ⊆
      (Finset.univ.filter fun j : Fin m =>
        (mismatchCount strat ys j : ℝ) <
          (-(ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) -
            Real.log (m : ℝ)) / (2 * α)) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ j, lt_of_le_of_lt hj.2 hthresh⟩
  have hcard :
      (Finset.univ.filter fun j : Fin m => (mismatchCount strat ys j : ℝ) ≤ e * (N : ℝ)).card ≤ L :=
    le_trans (Finset.card_le_card hsub) (fixedAlpha_mismatch_lower_bound L hm hα0 ys)
  exact mem_minMismatchListDecoder_of_card_le strat L ys (e * (N : ℝ)) hcard hi

/-! ### 3. Anytime Prefix Strategy (`c_(L+1)(t) ≥ ρ_L t - √(t log m)`) -/

/-- Horizon-independent anytime scale schedule `β_j = √((j+1) / log m)`. -/
noncomputable def anytimeBeta (m : ℕ) (j : ℕ) : ℝ :=
  Real.sqrt (((j + 1 : ℕ) : ℝ) / Real.log (m : ℝ))

/-- Horizon-independent deterministic feedback strategy. -/
noncomputable def anytimeStrategy {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) : FeedbackStrategy m :=
  scheduleStrategy L hm (anytimeBeta m)

lemma sum_inv_sqrt_le (t : ℕ) :
    ∑ j ∈ Finset.range t, (1 : ℝ) / Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep :
        (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
      have hk1 : (0 : ℝ) < Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.2 (by exact_mod_cast Nat.succ_pos k)
      rw [div_le_iff₀ hk1]
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by
        rw [Real.mul_self_sqrt (by positivity)]; push_cast; rfl
      have hsq2 : (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) + 1 / 2 := by
        have hmul : (Real.sqrt (k : ℝ) * Real.sqrt ((k +
            1 : ℕ) : ℝ)) ^ 2 ≤ ((k : ℝ) + 1 / 2) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          push_cast; nlinarith
        have hnn : 0 ≤ (k : ℝ) + 1 / 2 := by positivity
        nlinarith [sq_nonneg (Real.sqrt (k : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) - ((k : ℝ) + 1 / 2))]
      nlinarith
    linarith

/-- **Theorem (Anytime Prefix Guarantee for all `L ≥ 1`).**
For every `L ≥ 1` and `m ≥ L + 1` (hence `m ≥ 2`), the single horizon-independent
strategy `anytimeStrategy L hm` guarantees on EVERY transcript `ys` of EVERY
length `t ≥ 1` that at most `L` messages have mismatch count strictly below
`ρ_L * t - √(t * log m)`. -/
theorem anytime_prefix_bound {m : ℕ} (L : ℕ) (hL : 1 ≤ L) (hm : L + 1 ≤ m)
    (ys : List Bool) (ht : 1 ≤ ys.length) :
    (Finset.univ.filter fun i : Fin m =>
      (mismatchCount (anytimeStrategy L hm) ys i : ℝ) <
        optRadius L * (ys.length : ℝ) - Real.sqrt ((ys.length :
            ℝ) * Real.log (m : ℝ))).card ≤ L := by
  have hm2 : 2 ≤ m := by omega
  have hlogm : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < m by omega))
  have hWpos : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
  have hbeta_pos : ∀ j : ℕ, 0 < anytimeBeta m j := fun j =>
    Real.sqrt_pos.2 (div_pos (by exact_mod_cast Nat.succ_pos j) hlogm)
  have hbeta_mono : Monotone (anytimeBeta m) := by
    intro a b hab
    unfold anytimeBeta
    refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hlogm.le)
    exact_mod_cast Nat.succ_le_succ hab
  -- Telescoping bound: for all `zs`, `smoothPot L (anytimeBeta m zs.length) x(zs) ≤ ...`
  have htele : ∀ (zs : List Bool),
      smoothPot L (anytimeBeta m zs.length) (centeredState (anytimeStrategy L hm) zs) ≤
        (zs.length : ℝ) +
          ((totalWeight L : ℝ) / 2) *
            ∑ j ∈ Finset.range zs.length, (1 : ℝ) / anytimeBeta m j := by
    intro zs
    induction zs using List.reverseRecOn with
    | nil =>
      have h0 : centeredState (anytimeStrategy L hm) [] = fun _ => 0 := by
        funext i; exact centeredState_nil _ i
      rw [h0]
      simp only [List.length_nil, Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero,
        add_zero]
      exact smoothPot_zero_le_zero L hm (hbeta_pos 0)
    | append_singleton zs b ih =>
      unfold anytimeStrategy at ih ⊢
      rw [centeredState_scheduleStrategy_append]
      set x := centeredState (scheduleStrategy L hm (anytimeBeta m)) zs
      set β := anytimeBeta m zs.length
      set s := peelingSign L hm β x
      set δ := peelingDelta L hm β x
      have hanti :
          smoothPot L (anytimeBeta m (zs ++ [b]).length) (fun i => x i +
              signVal b * signVal (s i)) ≤
            smoothPot L β (fun i => x i + signVal b * signVal (s i)) :=
        smoothPot_antitone_beta L hm (hbeta_pos zs.length)
          (hbeta_mono (by simp)) _
      have hone :
          smoothPot L β (fun i => x i + signVal b * signVal (s i)) - smoothPot L β x ≤
            signVal b * δ + (totalWeight L : ℝ) / (2 * β) :=
        smoothPot_step_quad L hm (hbeta_pos zs.length) x b
      have hbδ : signVal b * δ ≤ 1 := by
        have h1 : |signVal b * δ| ≤ 1 := by
          rw [abs_mul, abs_signVal, one_mul]
          exact abs_peelingDelta_le_one L hm (hbeta_pos zs.length) x
        exact (abs_le.1 h1).2
      have hlen : (zs ++ [b]).length = zs.length + 1 := by simp
      rw [hlen] at hanti ⊢
      rw [Finset.sum_range_succ]
      push_cast
      have hdiv : (totalWeight L : ℝ) / (2 * β) = (totalWeight L : ℝ) / 2 * (1 / β) := by ring
      linarith
  have htele_exact :
      smoothPot L (anytimeBeta m (ys.length - 1)) (centeredState (anytimeStrategy L hm) ys) ≤
        (ys.length : ℝ) +
          ((totalWeight L : ℝ) / 2) *
            ∑ j ∈ Finset.range ys.length, (1 : ℝ) / anytimeBeta m j := by
    have hne_ys : ys ≠ [] := List.ne_nil_of_length_pos (by omega)
    set zs := ys.dropLast
    set b := ys.getLast hne_ys
    have hys : ys = zs ++ [b] := (List.dropLast_append_getLast hne_ys).symm
    rw [hys]
    have hlen : (zs ++ [b]).length - 1 = zs.length := by simp
    rw [hlen]
    unfold anytimeStrategy
    rw [centeredState_scheduleStrategy_append]
    set x := centeredState (scheduleStrategy L hm (anytimeBeta m)) zs
    set β := anytimeBeta m zs.length
    set s := peelingSign L hm β x
    set δ := peelingDelta L hm β x
    have hone :
        smoothPot L β (fun i => x i + signVal b * signVal (s i)) - smoothPot L β x ≤
          signVal b * δ + (totalWeight L : ℝ) / (2 * β) :=
      smoothPot_step_quad L hm (hbeta_pos zs.length) x b
    have hbδ : signVal b * δ ≤ 1 := by
      have h1 : |signVal b * δ| ≤ 1 := by
        rw [abs_mul, abs_signVal, one_mul]
        exact abs_peelingDelta_le_one L hm (hbeta_pos zs.length) x
      exact (abs_le.1 h1).2
    have hprev := htele zs
    unfold anytimeStrategy at hprev
    have hlen2 : (zs ++ [b]).length = zs.length + 1 := by simp
    rw [hlen2, Finset.sum_range_succ]
    push_cast
    have hdiv : (totalWeight L : ℝ) / (2 * β) = (totalWeight L : ℝ) / 2 * (1 / β) := by ring
    linarith
  -- Bound the sum of `1 / anytimeBeta m j` by `2 * √(t * log m)`
  have hsum_beta :
      ∑ j ∈ Finset.range ys.length, (1 : ℝ) / anytimeBeta m j ≤
        2 * Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ)) := by
    have hterm : ∀ j : ℕ, (1 : ℝ) / anytimeBeta m j =
        Real.sqrt (Real.log (m : ℝ)) * ((1 : ℝ) / Real.sqrt ((j + 1 : ℕ) : ℝ)) := by
      intro j
      unfold anytimeBeta
      rw [Real.sqrt_div (by positivity)]
      field_simp [(Real.sqrt_pos.2 hlogm).ne', (Real.sqrt_pos.2 (show (0 : ℝ) <
          ((j + 1 : ℕ) : ℝ) by positivity)).ne']
    simp_rw [hterm, ← Finset.mul_sum]
    calc
      Real.sqrt (Real.log (m : ℝ)) * ∑ j ∈ Finset.range ys.length, (1 : ℝ) /
          Real.sqrt ((j + 1 : ℕ) : ℝ)
        ≤ Real.sqrt (Real.log (m : ℝ)) * (2 * Real.sqrt (ys.length : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le ys.length) (Real.sqrt_nonneg _)
      _ = 2 * Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ)) := by
          rw [Real.sqrt_mul (Nat.cast_nonneg _)]; ring
  -- Bound `anytimeBeta m (ys.length - 1) * log m = √(t * log m)`
  have hlast_beta :
      anytimeBeta m (ys.length - 1) * Real.log (m : ℝ) =
        Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ)) := by
    unfold anytimeBeta
    have hsub1 : ((ys.length - 1 + 1 : ℕ) : ℝ) = (ys.length : ℝ) := by
      have : ys.length - 1 + 1 = ys.length := by omega
      rw [this]
    rw [hsub1, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
    have hne : Real.sqrt (Real.log (m : ℝ)) ≠ 0 := (Real.sqrt_pos.2 hlogm).ne'
    field_simp [hne]
    exact (Real.sq_sqrt hlogm.le).symm
  set x := centeredState (anytimeStrategy L hm) ys
  have hlow1 := smoothPot_ge_self_sub L hm (hbeta_pos (ys.length - 1)) x
  have hlow2 := totalWeight_mul_kth_le_dyadicOrderPot L hm x
  have hW_x :
      (totalWeight L : ℝ) * sortedDesc x ⟨L, by omega⟩ ≤
        (ys.length : ℝ) +
          2 * (totalWeight L : ℝ) * Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ)) := by
    have h1 : (totalWeight L : ℝ) * anytimeBeta m (ys.length - 1) * Real.log (m : ℝ) =
        (totalWeight L : ℝ) * Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ)) := by
      rw [mul_assoc, hlast_beta]
    nlinarith
  have hxK :
      sortedDesc x ⟨L, by omega⟩ ≤
        (ys.length : ℝ) / (totalWeight L : ℝ) +
          2 * Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ)) := by
    have hmul : (totalWeight L : ℝ) * sortedDesc x ⟨L, by omega⟩ ≤
        (totalWeight L : ℝ) *
          ((ys.length : ℝ) / (totalWeight L : ℝ) +
            2 * Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ))) := by
      have hrew : (totalWeight L : ℝ) * ((ys.length : ℝ) / (totalWeight L : ℝ) +
            2 * Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ))) =
          (ys.length : ℝ) +
            2 * (totalWeight L : ℝ) * Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ)) := by
        field_simp [hWpos.ne']
      linarith
    exact le_of_mul_le_mul_left hmul hWpos
  have hcard := card_filter_gt_le_of_sortedDesc_le x L hm hxK
  have hfilt :
      (Finset.univ.filter fun i : Fin m =>
        (mismatchCount (anytimeStrategy L hm) ys i : ℝ) <
          optRadius L * (ys.length : ℝ) - Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ))) =
      (Finset.univ.filter fun i : Fin m =>
        (ys.length : ℝ) / (totalWeight L : ℝ) +
          2 * Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ)) < x i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, x, centeredState]
    rw [optRadius_eq_half_sub]
    have hident :
        2 * (((totalWeight L : ℝ) - 1) / (2 * (totalWeight L : ℝ)) * (ys.length : ℝ)) =
          (ys.length : ℝ) - (ys.length : ℝ) / (totalWeight L : ℝ) := by
      field_simp [hWpos.ne']
    constructor <;> intro h <;> linarith
  rw [hfilt]
  exact hcard

end FeedbackListDecoding
