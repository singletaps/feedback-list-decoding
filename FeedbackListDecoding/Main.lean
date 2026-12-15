module

public import FeedbackListDecoding.CapacityAchievability
public import FeedbackListDecoding.Radius
public import FeedbackListDecoding.ZeroRate

/-!
# Binary feedback list-decoding capacity

For fixed $L\ge 1$ and $0<e<\rho_L$, `G4L-CAPACITY`, equations (1)–(2), gives a
limit in bits per channel use. The receiver must include every message within the
integer error budget for the received transcript.

* `exact_list_decoding_capacity` identifies the limit and the dual supremum.
* `exact_list_decoding_capacity_piecewise` gives both branches.
* `list_capacity_limsup` gives the original upper-limit formulation.
* `existsUnique_lamStar` and `list_capacity_transition` verify the junction.

For background on the adversarial radius see
[Gupta and Zhang](https://doi.org/10.4230/LIPIcs.ITCS.2025.60).
-/

@[expose] public section

namespace FeedbackListDecoding

/-- No zero-cardinality convention for the logarithm is needed in the capacity theorem. -/
theorem maxListCodeSize_pos {L : ℕ} (hL : 1 ≤ L) (n : ℕ) {e : ℝ} (he : 0 ≤ e) :
    0 < maxListCodeSize L n e :=
  le_trans hL (le_maxListCodeSize he (admissibleListCode_of_le L n e le_rfl))

/-- The zero root is excluded. There is exactly one positive solution. -/
theorem existsUnique_lamStar {L : ℕ} (hL : 1 ≤ L) :
    ∃! u : ℝ, 0 < u ∧ Real.log (Real.cosh u) = u / (totalWeight L : ℝ) := by
  obtain ⟨a, ha, he, _, _⟩ := exists_unique_lamStar hL
  refine ⟨a, ⟨ha, he⟩, ?_⟩
  rintro b ⟨hb, hbe⟩
  apply strictMonoOn_logCosh_div.injOn (Set.mem_Ioi.mpr hb) (Set.mem_Ioi.mpr ha)
  dsimp only
  rw [hbe, he, div_right_comm b, div_self hb.ne', div_right_comm a, div_self ha.ne']

/-- The entropy and linear formulas agree at the shared endpoint in equation (2). -/
theorem list_capacity_transition {L : ℕ} {u : ℝ} (hu : 0 < u)
    (he : Real.log (Real.cosh u) = u / (totalWeight L : ℝ)) :
    let t := (1 + Real.exp (2 * u))⁻¹
    1 - binEntropy t = (2 * u / Real.log 2) * (optRadius L - t) := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 / 2 := by
    have h : 1 < Real.exp (2 * u) := Real.one_lt_exp_iff.2 (by positivity)
    unfold t
    rw [inv_lt_comm₀ (by linarith) (by norm_num)]
    linarith
  obtain ⟨_, hfen⟩ := fenchel_binEntropy_eq ht ht'
  have hu' : (1 / 2) * Real.log ((1 - t) / t) = u := by
    have hr : (1 - t) / t = Real.exp (2 * u) := by
      unfold t
      have hd : 0 < 1 + Real.exp (2 * u) := by positivity
      field_simp [hd.ne']
      ring
    rw [hr, Real.log_exp]
    ring
  rw [hu', he] at hfen
  have hW : 0 < (totalWeight L : ℝ) := Nat.cast_pos.2 (totalWeight_pos L)
  rw [optRadius_eq_half_sub]
  apply mul_right_cancel₀ log2_pos_denom.ne'
  rw [← hfen]
  field_simp [hW.ne', log2_pos_denom.ne']
  ring

/-- Capacity in the original question. The limit theorem covers $L=1$ as well. -/
theorem list_capacity_limsup {L : ℕ} (hL : 1 ≤ L) {e : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) :
    Filter.limsup
      (fun n : ℕ => log2 (maxListCodeSize L n e : ℝ) / (n : ℝ)) Filter.atTop =
    sInf {v : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) e,
      v = ((optRadius L - e) / (optRadius L - t)) * (1 - binEntropy t)} :=
  (exact_list_decoding_capacity hL he0 heρ).1.limsup_eq

end FeedbackListDecoding
