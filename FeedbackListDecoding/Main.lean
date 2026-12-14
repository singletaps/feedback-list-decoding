import FeedbackListDecoding.Defs
import FeedbackListDecoding.Converse
import FeedbackListDecoding.GreedyBalance
import FeedbackListDecoding.Potential
import FeedbackListDecoding.Achievability
import FeedbackListDecoding.RandomNoise

/-!
# Main Theorem Index & Axiom Audit

This module re-checks concrete sanity identities (`ρ₁ = 1/3`, `ρ₂ = 3/7`,
`ρ₃ = 7/15`, strict positivity of the achievable rate `klBern e (optRadius L)`),
packages the combined exact-radius theorem, and prints the exact axiom
footprint of every main theorem in `FeedbackListDecoding`.

Running `lake env lean FeedbackListDecoding/Main.lean` verifies that every
result uses zero `sorry` and depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace FeedbackListDecoding

/-- Concrete radius values: Berlekamp (`L=1`), Gupta–Zhang (`L=2`), and `L=3, 4`. -/
lemma optRadius_one : optRadius 1 = 1 / 3 := by unfold optRadius; norm_num
lemma optRadius_two : optRadius 2 = 3 / 7 := by unfold optRadius; norm_num
lemma optRadius_three : optRadius 3 = 7 / 15 := by unfold optRadius; norm_num
lemma optRadius_four : optRadius 4 = 15 / 31 := by unfold optRadius; norm_num

/-- Non-vacuity of the positive-rate theorem: `0 < D_KL(Bern(e) ‖ Bern(ρ))`
whenever `0 ≤ e < ρ < 1`. -/
lemma klBern_pos {e ρ : ℝ} (he0 : 0 ≤ e) (heρ : e < ρ) (hρ1 : ρ < 1) :
    0 < klBern e ρ := by
  have hρ0 : 0 < ρ := lt_of_le_of_lt he0 heρ
  have h1ρ : 0 < 1 - ρ := by linarith
  by_cases he : e = 0
  · subst he
    unfold klBern
    simp only [zero_div, Real.log_zero, mul_zero, sub_zero, zero_add, one_mul, one_div,
      Real.log_inv, neg_pos]
    exact Real.log_neg h1ρ (by linarith)
  · have he_pos : 0 < e := lt_of_le_of_ne he0 (Ne.symm he)
    have h1e : 0 < 1 - e := by linarith
    unfold klBern
    have h1 : Real.log (ρ / e) < ρ / e - 1 := by
      have hne : ρ / e ≠ 1 := by
        intro h
        have := (div_eq_one_iff_eq he_pos.ne').1 h
        linarith
      exact Real.log_lt_sub_one_of_pos (div_pos hρ0 he_pos) hne
    have h2 : Real.log ((1 - ρ) / (1 - e)) < (1 - ρ) / (1 - e) - 1 := by
      have hne : (1 - ρ) / (1 - e) ≠ 1 := by
        intro h
        have := (div_eq_one_iff_eq h1e.ne').1 h
        linarith
      exact Real.log_lt_sub_one_of_pos (div_pos h1ρ h1e) hne
    have hinv1 : Real.log (e / ρ) = -Real.log (ρ / e) := by
      rw [← Real.log_inv, inv_div]
    have hinv2 : Real.log ((1 - e) / (1 - ρ)) = -Real.log ((1 - ρ) / (1 - e)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv1, hinv2]
    have hm1 : e * Real.log (ρ / e) < ρ - e := by
      have := mul_lt_mul_of_pos_left h1 he_pos
      have hr : e * (ρ / e - 1) = ρ - e := by field_simp [he_pos.ne']
      linarith
    have hm2 : (1 - e) * Real.log ((1 - ρ) / (1 - e)) < (1 - ρ) - (1 - e) := by
      have := mul_lt_mul_of_pos_left h2 h1e
      have hr : (1 - e) * ((1 - ρ) / (1 - e) - 1) = (1 - ρ) - (1 - e) := by
        field_simp [h1e.ne']
      linarith
    linarith

/-- **Combined Exact Radius Theorem (all `L ≥ 1`).**
Packages both the matching adversarial converse (`m ≥ 2^(L+1) - 1`) and
positive-rate achievability for every error fraction `0 ≤ e < ρ_L` and every
rate `R < D_KL(Bern(e) ‖ Bern(ρ_L))` (strictly positive by `klBern_pos`). -/
theorem exact_list_decoding_radius {L : ℕ} (hL : 1 ≤ L) :
    (∀ {m N : ℕ}, totalWeight L ≤ m →
      ∀ (strat : FeedbackStrategy m) (dec : ListDecoder m),
        (∀ ys, ys.length = N → (dec ys).card ≤ L) →
        ∃ (ys : List Bool) (i : Fin m),
          ys.length = N ∧
          (mismatchCount strat ys i : ℤ) ≤ ⌈optRadius L * (N : ℝ)⌉ ∧
          i ∉ dec ys) ∧
    (∀ {e R : ℝ}, 0 ≤ e → e < optRadius L → R < klBern e (optRadius L) →
      ∃ α : ℝ, 0 < α ∧
        ∀ (m N : ℕ) (hm : L + 1 ≤ m), 1 ≤ N → Real.log (m : ℝ) ≤ R * (N : ℝ) →
          let strat := fixedAlphaStrategy L hm α
          let dec := minMismatchListDecoder strat L
          (∀ ys, (dec ys).card ≤ L) ∧
          (∀ (ys : List Bool) (i : Fin m), ys.length = N →
            (mismatchCount strat ys i : ℝ) ≤ e * (N : ℝ) →
            i ∈ dec ys)) :=
  ⟨fun hm strat dec hdec => list_decoder_converse hm strat dec hdec,
   fun he0 he hR => positive_rate_list_decoding hL he0 he hR⟩

#print axioms optRadius_one
#print axioms optRadius_two
#print axioms optRadius_three
#print axioms optRadius_four
#print axioms klBern_pos
#print axioms exact_list_decoding_radius
#print axioms adversarial_converse
#print axioms list_decoder_converse
#print axioms fixedAlpha_mismatch_lower_bound
#print axioms positive_rate_list_decoding
#print axioms anytime_prefix_bound
#print axioms bsc_list_decoding_achievability
#print axioms bsc_list_decoding_converse

end FeedbackListDecoding
