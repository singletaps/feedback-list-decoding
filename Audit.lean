module

import FeedbackListDecoding
import Lean.Util.CollectAxioms

/-!
# Standalone tests and axiom audit

Run `lake env lean Audit.lean`. This file is outside the library import graph.
The original handoff selection comes first. The final check covers all imported
project module entries, including compiler-generated declarations.
-/

namespace FeedbackListDecoding

/-- Every message is consistent with an empty transcript. -/
example (L : ℕ) (e : ℝ) (m : ℕ) : AdmissibleListCode L 0 e m ↔ m ≤ L := by
  refine ⟨?_, admissibleListCode_of_le L 0 e⟩
  rintro ⟨s, hs⟩
  simpa using hs [] rfl

/-- A constant encoder disagrees with the first bit and agrees with the second. -/
example (m : ℕ) (i : Fin m) :
    mismatchCount (fun _ _ => false) [true, false] i = 1 := by
  rw [show [true, false] = [true] ++ [false] by rfl, mismatchCount_append_singleton]
  rw [show [true] = [] ++ [true] by rfl, mismatchCount_append_singleton]
  simp

/-- With one channel use and one allowed error both messages remain possible.
This checks that the error budget is inclusive. -/
example : ¬AdmissibleListCode 1 1 1 2 := by
  intro hadm
  have h := admissibleListCode_full_hamming (a := 1) hadm (by norm_num)
  norm_num [Finset.sum_range_succ] at h

/-- The endpoint of the optimization at $t=0$ uses $0\log 0=0$. -/
example : 1 - binEntropy 0 = 1 := by simp

/-! ## Original handoff -/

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
#print axioms list_capacity_finite_converse
#print axioms list_capacity_converse
#print axioms hybrid_list_finite_bound
#print axioms list_capacity_achievability
#print axioms exact_list_decoding_capacity
#print axioms exact_list_decoding_capacity_piecewise
#print axioms optListCapacity_eq_piecewise

/-! ## Additional results and model checks -/

#print axioms list_capacity_limsup
#print axioms admissibleListCode_iff_exists_decoder
#print axioms admissibleListCode_bddAbove
#print axioms maxListCodeSize_admissible
#print axioms maxListCodeSize_pos
#print axioms existsUnique_lamStar
#print axioms list_capacity_transition
#print axioms listHybridPot_step
#print axioms sum_bscTranscriptProb_eq_one
#print axioms minimaxListError_bounds
#print axioms minimaxListError_log_bounds
#print axioms exact_zero_rate_list_exponent

end FeedbackListDecoding

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut names := ({} : NameSet)
  let mut mods : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FeedbackListDecoding).isPrefixOf mod then
      mods := mods + 1
      for name in data.constNames do
        let deps ← collectAxioms name
        for dep in deps do
          unless allowed.contains dep do throwError m!"Unexpected dependency {dep} in {name}"
        names := names.insert name
  if names.isEmpty then throwError "No local declarations found"
  logInfo m!"PASS  {mods} modules, {names.toList.length} declarations within the allowlist"
