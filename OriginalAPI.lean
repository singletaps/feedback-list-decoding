module

import FeedbackListDecoding

/-!
# Original interface regression tests

Each example applies a public result to the arguments of the original handoff.
Extra reflexivity tests compare definitions containing proof terms that Lean named
differently after the module migration. This file runs separately from the library.
-/

open scoped BigOperators

namespace FeedbackListDecoding

-- Achievability.lean

-- scheduleStateRev_eq_centeredState
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m)
    (β_sched : ℕ → ℝ) (ys : List Bool) :
    scheduleStateRev L hm β_sched ys.reverse =
      centeredState (scheduleStrategy L hm β_sched) ys :=
  @FeedbackListDecoding.scheduleStateRev_eq_centeredState m L hm β_sched ys

-- scheduleStrategy_eq_peelingSign
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m)
    (β_sched : ℕ → ℝ) (ys : List Bool) :
    scheduleStrategy L hm β_sched ys =
      peelingSign L hm (β_sched ys.length) (centeredState (scheduleStrategy L hm β_sched) ys) :=
  @FeedbackListDecoding.scheduleStrategy_eq_peelingSign m L hm β_sched ys

-- centeredState_scheduleStrategy_append
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m)
    (β_sched : ℕ → ℝ) (ys : List Bool) (b : Bool) :
    centeredState (scheduleStrategy L hm β_sched) (ys ++ [b]) =
      fun i => centeredState (scheduleStrategy L hm β_sched) ys i +
        signVal b * signVal (peelingSign L hm (β_sched ys.length)
          (centeredState (scheduleStrategy L hm β_sched) ys) i) :=
  @FeedbackListDecoding.centeredState_scheduleStrategy_append m L hm β_sched ys b

-- cosh_add_inv_W_sinh_eq
example (L : ℕ) (α : ℝ) :
    Real.cosh α + (1 / (totalWeight L : ℝ)) * Real.sinh α =
      Real.exp α * (1 - optRadius L + optRadius L * Real.exp (-2 * α)) :=
  @FeedbackListDecoding.cosh_add_inv_W_sinh_eq L α

-- fixedAlpha_smoothPot_le
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {α : ℝ} (hα : 0 < α)
    (ys : List Bool) :
    smoothPot L (1 / α) (centeredState (fixedAlphaStrategy L hm α) ys) ≤
      (ys.length : ℝ) * ((totalWeight L : ℝ) / α) *
        (α + Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α))) :=
  @FeedbackListDecoding.fixedAlpha_smoothPot_le m L hm α hα ys

-- fixedAlpha_mismatch_lower_bound
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {α : ℝ} (hα : 0 < α)
    (ys : List Bool) :
    (Finset.univ.filter fun i : Fin m =>
      (mismatchCount (fixedAlphaStrategy L hm α) ys i : ℝ) <
        (-(ys.length : ℝ) * Real.log (1 - optRadius L + optRadius L * Real.exp (-2 * α)) -
          Real.log (m : ℝ)) / (2 * α)).card ≤ L :=
  @FeedbackListDecoding.fixedAlpha_mismatch_lower_bound m L hm α hα ys

-- exists_alpha_gt_rate
example {e ρ R : ℝ} (he0 : 0 ≤ e) (heρ : e < ρ) (hρ1 : ρ < 1)
    (hR : R < klBern e ρ) :
    ∃ α : ℝ, 0 < α ∧ R < -2 * α * e - Real.log (1 - ρ + ρ * Real.exp (-2 * α)) :=
  @FeedbackListDecoding.exists_alpha_gt_rate e ρ R he0 heρ hρ1 hR

-- positive_rate_list_decoding
example {L : ℕ} (_hL : 1 ≤ L) {e R : ℝ}
    (he0 : 0 ≤ e) (he : e < optRadius L) (hR : R < klBern e (optRadius L)) :
    ∃ α : ℝ, 0 < α ∧
      ∀ (m N : ℕ) (hm : L + 1 ≤ m), 1 ≤ N → Real.log (m : ℝ) ≤ R * (N : ℝ) →
        let strat := fixedAlphaStrategy L hm α
        let dec := minMismatchListDecoder strat L
        (∀ ys, (dec ys).card ≤ L) ∧
        (∀ (ys : List Bool) (i : Fin m), ys.length = N →
          (mismatchCount strat ys i : ℝ) ≤ e * (N : ℝ) →
          i ∈ dec ys) :=
  @FeedbackListDecoding.positive_rate_list_decoding L _hL e R he0 he hR

-- sum_inv_sqrt_le
example (t : ℕ) :
    ∑ j ∈ Finset.range t, (1 : ℝ) / Real.sqrt ((j + 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (t : ℝ) :=
  @FeedbackListDecoding.sum_inv_sqrt_le t

-- anytime_prefix_bound
example {m : ℕ} (L : ℕ) (hL : 1 ≤ L) (hm : L + 1 ≤ m)
    (ys : List Bool) (ht : 1 ≤ ys.length) :
    (Finset.univ.filter fun i : Fin m =>
      (mismatchCount (anytimeStrategy L hm) ys i : ℝ) <
        optRadius L * (ys.length : ℝ) - Real.sqrt ((ys.length : ℝ) * Real.log (m : ℝ))).card ≤ L :=
  @FeedbackListDecoding.anytime_prefix_bound m L hL hm ys ht

-- CapacityAchievability.lean

-- hybridListStepRule_spec
example {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1)
    (x : Fin m → ℝ) (b : Bool) :
    let W : ℝ := (totalWeight L : ℝ)
    let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
    listHybridPot L lam A (fun i => x i + signVal b *
        signVal (hybridListStepRule hm hlam hA hη0 hη1 x i)) ≤
      listHybridPot L lam A x +
        max 1 (W * Real.log (Real.cosh lam) / lam) +
        2 * W / (A * η) + K_lam * η :=
  @FeedbackListDecoding.hybridListStepRule_spec L m hm lam A η hlam hA hη0 hη1 x b

-- centeredState_hybridListStrategy_eq
example {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) (ys : List Bool) :
    centeredState (hybridListStrategy hm hlam hA hη0 hη1) ys =
      runHybridStateRev hm hlam hA hη0 hη1 ys.reverse :=
  @FeedbackListDecoding.centeredState_hybridListStrategy_eq L m hm lam A η hlam hA hη0 hη1 ys

-- listHybridPot_hybridListStrategy_le
example {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) (ys : List Bool) :
    let W : ℝ := (totalWeight L : ℝ)
    let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
    listHybridPot L lam A (centeredState (hybridListStrategy hm hlam hA hη0 hη1) ys) ≤
      (W / lam) * Real.log (m : ℝ) +
      (ys.length : ℝ) * (max 1 (W * Real.log (Real.cosh lam) / lam) +
          2 * W / (A * η) + K_lam * η) :=
  @FeedbackListDecoding.listHybridPot_hybridListStrategy_le L m hm lam A η hlam hA hη0 hη1 ys

-- hybrid_list_finite_bound
example {L m n : ℕ} (hm : L + 1 ≤ m) (hn : 2 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    let W : ℝ := (totalWeight L : ℝ)
    let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
    ∃ strat : FeedbackStrategy m, ∀ ys : List Bool, ys.length = n →
      sortedDesc (centeredState strat ys) ⟨L, hm⟩ ≤
        Real.log (m : ℝ) / lam +
        (n : ℝ) * max (1 / W) (Real.log (Real.cosh lam) / lam) +
        (W / 2 + 2 + K_lam / W) * (n : ℝ) ^ ((2 : ℝ) / 3) :=
  @FeedbackListDecoding.hybrid_list_finite_bound L m n hm hn lam hlam

-- admissibleListCode_of_sortedDesc_lt
example {L m n : ℕ} (hm : L + 1 ≤ m) {e : ℝ}
    (strat : FeedbackStrategy m)
    (hbound : ∀ ys : List Bool, ys.length = n →
      sortedDesc (centeredState strat ys) ⟨L, hm⟩ < (1 - 2 * e) * (n : ℝ)) :
    AdmissibleListCode L n e m :=
  @FeedbackListDecoding.admissibleListCode_of_sortedDesc_lt L m n hm e strat hbound

-- list_capacity_achievability
example {L : ℕ} (hL : 1 ≤ L) {e ε : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      optListCapacity L e - ε ≤ log2 (maxListCodeSize L n e : ℝ) / (n : ℝ) :=
  @FeedbackListDecoding.list_capacity_achievability L hL e ε he0 heρ hε

-- exact_list_decoding_capacity
example {L : ℕ} (hL : 1 ≤ L) {e : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) :
    Filter.Tendsto
      (fun n : ℕ => log2 (maxListCodeSize L n e : ℝ) / (n : ℝ))
      Filter.atTop (nhds (optListCapacity L e)) ∧
    optListCapacity L e = dualListCapacity L e :=
  @FeedbackListDecoding.exact_list_decoding_capacity L hL e he0 heρ

-- exact_list_decoding_capacity_piecewise
example {L : ℕ} (hL : 1 ≤ L) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      Real.log (Real.cosh lamStar) = lamStar / (totalWeight L : ℝ) ∧
      0 < (1 + Real.exp (2 * lamStar))⁻¹ ∧
      (1 + Real.exp (2 * lamStar))⁻¹ < optRadius L ∧
      ∀ e : ℝ, 0 < e → e < optRadius L →
        Filter.Tendsto
          (fun n : ℕ => log2 (maxListCodeSize L n e : ℝ) / (n : ℝ))
          Filter.atTop
          (nhds (if e ≤ (1 + Real.exp (2 * lamStar))⁻¹ then 1 - binEntropy e
                 else (2 * lamStar / Real.log 2) * (optRadius L - e))) :=
  @FeedbackListDecoding.exact_list_decoding_capacity_piecewise L hL

-- CapacityConverse.lean

-- log2_pos_denom
example : 0 < Real.log 2 :=
  @FeedbackListDecoding.log2_pos_denom

-- log2_two_rpow
example (x : ℝ) : log2 ((2 : ℝ) ^ x) = x :=
  @FeedbackListDecoding.log2_two_rpow x

-- log2_two_pow
example (n : ℕ) : log2 ((2 : ℝ) ^ n) = (n : ℝ) :=
  @FeedbackListDecoding.log2_two_pow n

-- log2_mul
example {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x * y) = log2 x + log2 y :=
  @FeedbackListDecoding.log2_mul x y hx hy

-- log2_div
example {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    log2 (x / y) = log2 x - log2 y :=
  @FeedbackListDecoding.log2_div x y hx hy

-- log2_le_log2
example {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : log2 x ≤ log2 y :=
  @FeedbackListDecoding.log2_le_log2 x y hx hxy

-- binEntropy_zero
example : binEntropy 0 = 0 :=
  @FeedbackListDecoding.binEntropy_zero

-- binEntropy_one
example : binEntropy 1 = 0 :=
  @FeedbackListDecoding.binEntropy_one

-- binEntropy_half
example : binEntropy (1 / 2) = 1 :=
  @FeedbackListDecoding.binEntropy_half

-- admissibleListCode_iff_exists_decoder
example (L n : ℕ) (e : ℝ) (m : ℕ) :
    AdmissibleListCode L n e m ↔
      ∃ (strat : FeedbackStrategy m) (dec : ListDecoder m),
        (∀ ys : List Bool, ys.length = n → (dec ys).card ≤ L) ∧
        (∀ (ys : List Bool) (i : Fin m), ys.length = n →
          (mismatchCount strat ys i : ℤ) ≤ ⌊e * (n : ℝ)⌋ → i ∈ dec ys) :=
  @FeedbackListDecoding.admissibleListCode_iff_exists_decoder L n e m

-- admissibleListCode_of_le
example (L n : ℕ) (e : ℝ) {m : ℕ} (hm : m ≤ L) :
    AdmissibleListCode L n e m :=
  @FeedbackListDecoding.admissibleListCode_of_le L n e m hm

-- vecToList_snoc
example {j : ℕ} (y₀ : Fin j → Bool) (b : Bool) :
    vecToList (Fin.snoc y₀ b) = vecToList y₀ ++ [b] :=
  @FeedbackListDecoding.vecToList_snoc j y₀ b

-- outputVecToFlip_snoc_init
example {m j : ℕ} (strat : FeedbackStrategy m) (i : Fin m)
    (y₀ : Fin j → Bool) (b : Bool) :
    Fin.init (outputVecToFlip strat i (Fin.snoc y₀ b)) = outputVecToFlip strat i y₀ :=
  @FeedbackListDecoding.outputVecToFlip_snoc_init m j strat i y₀ b

-- outputVecToFlip_flipToOutputVec
example {m : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    ∀ {j : ℕ} (z : Fin j → Bool), outputVecToFlip strat i (flipToOutputVec strat i z) = z :=
  @FeedbackListDecoding.outputVecToFlip_flipToOutputVec m strat i

-- flipToOutputVec_outputVecToFlip
example {m : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    ∀ {j : ℕ} (y : Fin j → Bool), flipToOutputVec strat i (outputVecToFlip strat i y) = y :=
  @FeedbackListDecoding.flipToOutputVec_outputVecToFlip m strat i

-- mismatchCount_vecToList_eq_card_flip
example {m j : ℕ} (strat : FeedbackStrategy m) (i : Fin m)
    (y : Fin j → Bool) :
    mismatchCount strat (vecToList y) i =
      (Finset.univ.filter fun t : Fin j => outputVecToFlip strat i y t = true).card :=
  @FeedbackListDecoding.mismatchCount_vecToList_eq_card_flip m j strat i y

-- card_vec_weight
example (j k : ℕ) :
    (Finset.univ.filter fun z : Fin j → Bool =>
      (Finset.univ.filter fun t : Fin j => z t = true).card = k).card = Nat.choose j k :=
  @FeedbackListDecoding.card_vec_weight j k

-- card_output_mismatch_le_eq_sum_choose
example {m j : ℕ} (strat : FeedbackStrategy m)
    (i : Fin m) (a : ℕ) :
    (Finset.univ.filter fun y : Fin j → Bool => mismatchCount strat (vecToList y) i ≤ a).card =
      ∑ v ∈ Finset.range (a + 1), Nat.choose j v :=
  @FeedbackListDecoding.card_output_mismatch_le_eq_sum_choose m j strat i a

-- sum_prefix_le_eq_mul_sum_choose
example {m j : ℕ} (strat : FeedbackStrategy m) (a : ℕ) :
    ∑ y₁ : Fin j → Bool,
      (Finset.univ.filter fun i : Fin m => mismatchCount strat (vecToList y₁) i ≤ a).card =
      m * ∑ v ∈ Finset.range (a + 1), Nat.choose j v :=
  @FeedbackListDecoding.sum_prefix_le_eq_mul_sum_choose m j strat a

-- mismatchCount_append
example {m : ℕ} (strat : FeedbackStrategy m)
    (ys₁ ys₂ : List Bool) (i : Fin m) :
    mismatchCount strat (ys₁ ++ ys₂) i =
      mismatchCount strat ys₁ i + mismatchCount (fun y₂ => strat (ys₁ ++ y₂)) ys₂ i :=
  @FeedbackListDecoding.mismatchCount_append m strat ys₁ ys₂ i

-- admissibleListCode_full_hamming
example {L n m a : ℕ} {e : ℝ}
    (hadm : AdmissibleListCode L n e m) (ha : (a : ℤ) ≤ ⌊e * (n : ℝ)⌋) :
    m * (∑ v ∈ Finset.range (a + 1), Nat.choose n v) ≤ L * 2 ^ n :=
  @FeedbackListDecoding.admissibleListCode_full_hamming L n m a e hadm ha

-- admissibleListCode_bddAbove
example {L n : ℕ} {e : ℝ} (he0 : 0 ≤ e) :
    BddAbove { m : ℕ | AdmissibleListCode L n e m } :=
  @FeedbackListDecoding.admissibleListCode_bddAbove L n e he0

-- maxListCodeSize_admissible
example {L n : ℕ} {e : ℝ} (he0 : 0 ≤ e) :
    AdmissibleListCode L n e (maxListCodeSize L n e) :=
  @FeedbackListDecoding.maxListCodeSize_admissible L n e he0

-- le_maxListCodeSize
example {L n m : ℕ} {e : ℝ} (he0 : 0 ≤ e)
    (hadm : AdmissibleListCode L n e m) : m ≤ maxListCodeSize L n e :=
  @FeedbackListDecoding.le_maxListCodeSize L n m e he0 hadm

-- list_capacity_finite_converse
example {L n j a : ℕ} {e : ℝ} (he0 : 0 ≤ e)
    (hjn : j ≤ n)
    (hcond : (a : ℤ) + ⌈optRadius L * ((n - j : ℕ) : ℝ)⌉ ≤ ⌊e * (n : ℝ)⌋) :
    maxListCodeSize L n e * (∑ v ∈ Finset.range (a + 1), Nat.choose j v) ≤
      (totalWeight L - 1) * 2 ^ j :=
  @FeedbackListDecoding.list_capacity_finite_converse L n j a e he0 hjn hcond

-- continuousOn_mul_log_nonneg
example :
    ContinuousOn (fun x : ℝ => x * Real.log x) (Set.Ici 0) :=
  @FeedbackListDecoding.continuousOn_mul_log_nonneg

-- continuousOn_binEntropy
example : ContinuousOn binEntropy (Set.Icc 0 1) :=
  @FeedbackListDecoding.continuousOn_binEntropy

-- binom_term_le_mode
example {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    let q : ℝ := (k : ℝ) / (j : ℝ)
    ∀ r : ℕ, r ≤ j →
      (Nat.choose j r : ℝ) * q ^ r * (1 - q) ^ (j - r) ≤
        (Nat.choose j k : ℝ) * q ^ k * (1 - q) ^ (j - k) :=
  @FeedbackListDecoding.binom_term_le_mode j k hk0 hkj

-- choose_ge_two_pow_entropy
example {j k : ℕ} (hk0 : 0 < k) (hkj : k < j) :
    (1 : ℝ) / ((j : ℝ) + 1) * (2 : ℝ) ^ ((j : ℝ) * binEntropy ((k : ℝ) / (j : ℝ))) ≤
      (Nat.choose j k : ℝ) :=
  @FeedbackListDecoding.choose_ge_two_pow_entropy j k hk0 hkj

-- tendsto_log2_const_mul_n_div_n
example {c : ℝ} (hc : 0 < c) :
    Filter.Tendsto (fun n : ℕ => log2 (c * ((n : ℝ) + 1)) / (n : ℝ)) Filter.atTop (nhds 0) :=
  @FeedbackListDecoding.tendsto_log2_const_mul_n_div_n c hc

-- list_capacity_converse_at_t
example {L : ℕ} (hL : 1 ≤ L) {e t ε : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) (ht0 : 0 ≤ t) (hte : t ≤ e) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      log2 (maxListCodeSize L n e : ℝ) / (n : ℝ) ≤
        ((optRadius L - e) / (optRadius L - t)) * (1 - binEntropy t) + ε :=
  @FeedbackListDecoding.list_capacity_converse_at_t L hL e t ε he0 heρ ht0 hte hε

-- list_capacity_converse
example {L : ℕ} (hL : 1 ≤ L) {e ε : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      log2 (maxListCodeSize L n e : ℝ) / (n : ℝ) ≤ optListCapacity L e + ε :=
  @FeedbackListDecoding.list_capacity_converse L hL e ε he0 heρ hε

-- fenchel_binEntropy_eq
example {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1 / 2) :
    let lam_z : ℝ := (1 / 2) * Real.log ((1 - z) / z)
    0 < lam_z ∧
    (1 - 2 * z) * lam_z - Real.log (Real.cosh lam_z) = (1 - binEntropy z) * Real.log 2 :=
  @FeedbackListDecoding.fenchel_binEntropy_eq z hz0 hz1

-- dual_term_le_binEntropy
example {z lam : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1 / 2) (hlam : 0 < lam) :
    (1 - 2 * z) * lam - Real.log (Real.cosh lam) ≤ (1 - binEntropy z) * Real.log 2 :=
  @FeedbackListDecoding.dual_term_le_binEntropy z lam hz0 hz1 hlam

-- strictMonoOn_logCosh_div
example :
    StrictMonoOn (fun lam : ℝ => Real.log (Real.cosh lam) / lam) (Set.Ioi 0) :=
  @FeedbackListDecoding.strictMonoOn_logCosh_div

-- exists_unique_lamStar
example {L : ℕ} (hL : 1 ≤ L) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      Real.log (Real.cosh lamStar) = lamStar / (totalWeight L : ℝ) ∧
      0 < (1 + Real.exp (2 * lamStar))⁻¹ ∧
      (1 + Real.exp (2 * lamStar))⁻¹ < optRadius L :=
  @FeedbackListDecoding.exists_unique_lamStar L hL

-- dual_le_primal_list
example {L : ℕ} (hL : 1 ≤ L) {e t lam : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) (ht0 : 0 ≤ t) (hte : t ≤ e) (hlam : 0 < lam) :
    ((1 - 2 * e) * lam - max (lam / (totalWeight L : ℝ)) (Real.log (Real.cosh lam))) / Real.log 2 ≤
      ((optRadius L - e) / (optRadius L - t)) * (1 - binEntropy t) :=
  @FeedbackListDecoding.dual_le_primal_list L hL e t lam he0 heρ ht0 hte hlam

-- optListCapacity_eq_piecewise
example {L : ℕ} (hL : 1 ≤ L) {e lamStar : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L)
    (hlamStar0 : 0 < lamStar)
    (hlamStarEq : Real.log (Real.cosh lamStar) = lamStar / (totalWeight L : ℝ)) :
    let tStar := (1 + Real.exp (2 * lamStar))⁻¹
    optListCapacity L e =
      (if e ≤ tStar then 1 - binEntropy e
       else (2 * lamStar / Real.log 2) * (optRadius L - e)) ∧
    (∃ lam : ℝ, 0 < lam ∧
      ((1 - 2 * e) * lam - max (lam / (totalWeight L : ℝ))
          (Real.log (Real.cosh lam))) / Real.log 2 =
        optListCapacity L e) ∧
    dualListCapacity L e = optListCapacity L e :=
  @FeedbackListDecoding.optListCapacity_eq_piecewise L hL e lamStar he0 heρ hlamStar0 hlamStarEq

-- Converse.lean

-- smallestSubset_subset
example {m : ℕ} (counts : Fin m → ℕ) (S : Finset (Fin m)) (k : ℕ) :
    smallestSubset counts S k ⊆ S :=
  @FeedbackListDecoding.smallestSubset_subset m counts S k

-- card_smallestSubset
example {m : ℕ} (counts : Fin m → ℕ) (S : Finset (Fin m)) {k : ℕ}
    (hk : k ≤ S.card) :
    (smallestSubset counts S k).card = k :=
  @FeedbackListDecoding.card_smallestSubset m counts S k hk

-- smallestSubset_le_compl
example {m : ℕ} (counts : Fin m → ℕ) (S : Finset (Fin m)) (k : ℕ)
    {i j : Fin m} (hi : i ∈ smallestSubset counts S k)
    (hj : j ∈ S \ smallestSubset counts S k) :
    counts i ≤ counts j :=
  @FeedbackListDecoding.smallestSubset_le_compl m counts S k i j hi hj

-- two_mul_sum_smallestSubset_le
example {m : ℕ} (counts : Fin m → ℕ)
    (S : Finset (Fin m)) {r : ℕ} (hcard : S.card = 2 * r) :
    2 * ∑ i ∈ smallestSubset counts S r, (counts i : ℤ) ≤ ∑ i ∈ S, (counts i : ℤ) :=
  @FeedbackListDecoding.two_mul_sum_smallestSubset_le m counts S r hcard

-- reduceOnce_inv
example {m : ℕ} {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ} {h : ℕ}
    {st : VirtualAdvState m} (hinv : VirtualAdvInv S0 L theta h st) :
    VirtualAdvInv S0 L theta h (reduceOnce theta h st) :=
  @FeedbackListDecoding.reduceOnce_inv m S0 L theta h st hinv

-- reduceState_inv
example {m : ℕ} {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ} {h : ℕ}
    (fuel : ℕ) {st : VirtualAdvState m} (hinv : VirtualAdvInv S0 L theta h st) :
    VirtualAdvInv S0 L theta h (reduceState theta h fuel st) :=
  @FeedbackListDecoding.reduceState_inv m S0 L theta h fuel st hinv

-- reduceOnce_counts
example {m : ℕ} (theta : ℤ) (h : ℕ) (st : VirtualAdvState m) :
    (reduceOnce theta h st).counts = st.counts :=
  @FeedbackListDecoding.reduceOnce_counts m theta h st

-- reduceState_counts
example {m : ℕ} (theta : ℤ) (h : ℕ) (fuel : ℕ) (st : VirtualAdvState m) :
    (reduceState theta h fuel st).counts = st.counts :=
  @FeedbackListDecoding.reduceState_counts m theta h fuel st

-- reduceOnce_ell_or_strict
example {m : ℕ} (theta : ℤ) (h : ℕ) (st : VirtualAdvState m) :
    (reduceOnce theta h st).ell = 0 ∨
    (∀ i ∈ (reduceOnce theta h st).active, (st.counts i : ℤ) ≠ theta - (h : ℤ)) ∨
    (reduceOnce theta h st).ell < st.ell :=
  @FeedbackListDecoding.reduceOnce_ell_or_strict m theta h st

-- reduceState_ready
example {m : ℕ} (theta : ℤ) (h : ℕ) :
    ∀ (fuel : ℕ) (st : VirtualAdvState m), st.ell ≤ fuel →
      (reduceState theta h fuel st).ell = 0 ∨
      ∀ i ∈ (reduceState theta h fuel st).active,
        ((reduceState theta h fuel st).counts i : ℤ) ≠ theta - (h : ℤ) :=
  @FeedbackListDecoding.reduceState_ready m theta h

-- virtualAdvStep_counts
example {m : ℕ} (theta : ℤ) (h : ℕ) (st : VirtualAdvState m)
    (q : Fin m → Bool) (i : Fin m) :
    (virtualAdvStep theta h st q).2.counts i =
      st.counts i + if q i ≠ (virtualAdvStep theta h st q).1 then 1 else 0 :=
  @FeedbackListDecoding.virtualAdvStep_counts m theta h st q i

-- virtualAdvStep_inv
example {m : ℕ} {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ} {h : ℕ}
    {st : VirtualAdvState m} (hinv : VirtualAdvInv S0 L theta (h + 1) st)
    (q : Fin m → Bool) :
    VirtualAdvInv S0 L theta h (virtualAdvStep theta (h + 1) st q).2 :=
  @FeedbackListDecoding.virtualAdvStep_inv m S0 L theta h st hinv q

-- initVirtualAdv_inv
example {m : ℕ} {S0 : Finset (Fin m)} {L N : ℕ}
    (hS0 : S0.card = 2 ^ (L + 1) - 1) :
    VirtualAdvInv S0 L ⌈optRadius L * (N : ℝ)⌉ N (initVirtualAdv S0 L) :=
  @FeedbackListDecoding.initVirtualAdv_inv m S0 L N hS0

-- succ_le_two_pow_succ_sub_one
example (k : ℕ) : k + 1 ≤ 2 ^ (k + 1) - 1 :=
  @FeedbackListDecoding.succ_le_two_pow_succ_sub_one k

-- virtualAdvInv_final_card
example {m : ℕ} {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ}
    {st : VirtualAdvState m} (hinv : VirtualAdvInv S0 L theta 0 st) :
    L + 1 ≤ (S0.filter fun i => (st.counts i : ℤ) ≤ theta).card :=
  @FeedbackListDecoding.virtualAdvInv_final_card m S0 L theta st hinv

-- runVirtualAdvOnStrat_spec
example {m : ℕ} (strat : FeedbackStrategy m)
    {S0 : Finset (Fin m)} {L : ℕ} {theta : ℤ} :
    ∀ (h : ℕ) (ys : List Bool) (st : VirtualAdvState m),
      VirtualAdvInv S0 L theta h st →
      (∀ i, st.counts i = mismatchCount strat ys i) →
      let out := runVirtualAdvOnStrat strat theta h ys st
      out.1.length = ys.length + h ∧
      VirtualAdvInv S0 L theta 0 out.2 ∧
      ∀ i, out.2.counts i = mismatchCount strat out.1 i :=
  @FeedbackListDecoding.runVirtualAdvOnStrat_spec m strat S0 L theta

-- adversarial_converse
example {L m N : ℕ} (hm : totalWeight L ≤ m)
    (strat : FeedbackStrategy m) :
    ∃ ys : List Bool, ys.length = N ∧
      L + 1 ≤ (Finset.univ.filter fun i : Fin m =>
        (mismatchCount strat ys i : ℤ) ≤ ⌈optRadius L * (N : ℝ)⌉).card :=
  @FeedbackListDecoding.adversarial_converse L m N hm strat

-- list_decoder_converse
example {L m N : ℕ} (hm : totalWeight L ≤ m)
    (strat : FeedbackStrategy m) (dec : ListDecoder m)
    (hdec : ∀ ys, ys.length = N → (dec ys).card ≤ L) :
    ∃ (ys : List Bool) (i : Fin m),
      ys.length = N ∧
      (mismatchCount strat ys i : ℤ) ≤ ⌈optRadius L * (N : ℝ)⌉ ∧
      i ∉ dec ys :=
  @FeedbackListDecoding.list_decoder_converse L m N hm strat dec hdec

-- Defs.lean

-- signVal_true
example : signVal true = 1 :=
  @FeedbackListDecoding.signVal_true

-- signVal_false
example : signVal false = -1 :=
  @FeedbackListDecoding.signVal_false

-- signVal_sq
example (b : Bool) : signVal b ^ 2 = 1 :=
  @FeedbackListDecoding.signVal_sq b

-- abs_signVal
example (b : Bool) : |signVal b| = 1 :=
  @FeedbackListDecoding.abs_signVal b

-- signVal_mul_self
example (b : Bool) : signVal b * signVal b = 1 :=
  @FeedbackListDecoding.signVal_mul_self b

-- signVal_mul_eq
example (a b : Bool) :
    signVal a * signVal b = if a = b then 1 else -1 :=
  @FeedbackListDecoding.signVal_mul_eq a b

-- totalWeight_pos
example (L : ℕ) : 0 < totalWeight L :=
  @FeedbackListDecoding.totalWeight_pos L

-- totalWeight_cast
example (L : ℕ) :
    (totalWeight L : ℝ) = (2 : ℝ) ^ (L + 1) - 1 :=
  @FeedbackListDecoding.totalWeight_cast L

-- halfWeight_cast
example (L : ℕ) :
    (halfWeight L : ℝ) = (2 : ℝ) ^ L - 1 :=
  @FeedbackListDecoding.halfWeight_cast L

-- totalWeight_eq_two_mul_halfWeight_add_one
example (L : ℕ) :
    totalWeight L = 2 * halfWeight L + 1 :=
  @FeedbackListDecoding.totalWeight_eq_two_mul_halfWeight_add_one L

-- optRadius_eq_half_sub
example (L : ℕ) :
    optRadius L = ((totalWeight L : ℝ) - 1) / (2 * (totalWeight L : ℝ)) :=
  @FeedbackListDecoding.optRadius_eq_half_sub L

-- one_sub_optRadius
example (L : ℕ) :
    1 - optRadius L = ((totalWeight L : ℝ) + 1) / (2 * (totalWeight L : ℝ)) :=
  @FeedbackListDecoding.one_sub_optRadius L

-- optRadius_pos
example {L : ℕ} (hL : 1 ≤ L) : 0 < optRadius L :=
  @FeedbackListDecoding.optRadius_pos L hL

-- optRadius_lt_half
example (L : ℕ) : optRadius L < 1 / 2 :=
  @FeedbackListDecoding.optRadius_lt_half L

-- mismatchCount_nil
example {m : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    mismatchCount strat [] i = 0 :=
  @FeedbackListDecoding.mismatchCount_nil m strat i

-- mismatchCount_append_singleton
example {m : ℕ} (strat : FeedbackStrategy m)
    (ys : List Bool) (b : Bool) (i : Fin m) :
    mismatchCount strat (ys ++ [b]) i =
      mismatchCount strat ys i + if strat ys i ≠ b then 1 else 0 :=
  @FeedbackListDecoding.mismatchCount_append_singleton m strat ys b i

-- mismatchCount_le_length
example {m : ℕ} (strat : FeedbackStrategy m)
    (ys : List Bool) (i : Fin m) :
    mismatchCount strat ys i ≤ ys.length :=
  @FeedbackListDecoding.mismatchCount_le_length m strat ys i

-- centeredState_nil
example {m : ℕ} (strat : FeedbackStrategy m) (i : Fin m) :
    centeredState strat [] i = 0 :=
  @FeedbackListDecoding.centeredState_nil m strat i

-- centeredState_append_singleton
example {m : ℕ} (strat : FeedbackStrategy m)
    (ys : List Bool) (b : Bool) (i : Fin m) :
    centeredState strat (ys ++ [b]) i =
      centeredState strat ys i + signVal b * signVal (strat ys i) :=
  @FeedbackListDecoding.centeredState_append_singleton m strat ys b i

-- mismatchLe_refl
example {m : ℕ} (strat : FeedbackStrategy m) (ys : List Bool) (i : Fin m) :
    mismatchLe strat ys i i :=
  @FeedbackListDecoding.mismatchLe_refl m strat ys i

-- card_minMismatchListDecoder_le
example {m : ℕ} (strat : FeedbackStrategy m) (L : ℕ) (ys : List Bool) :
    (minMismatchListDecoder strat L ys).card ≤ L :=
  @FeedbackListDecoding.card_minMismatchListDecoder_le m strat L ys

-- mem_minMismatchListDecoder_of_card_le
example {m : ℕ} (strat : FeedbackStrategy m)
    (L : ℕ) (ys : List Bool) (e : ℝ)
    (hcard : (Finset.univ.filter fun j : Fin m => (mismatchCount strat ys j : ℝ) ≤ e).card ≤ L)
    {i : Fin m} (hi : (mismatchCount strat ys i : ℝ) ≤ e) :
    i ∈ minMismatchListDecoder strat L ys :=
  @FeedbackListDecoding.mem_minMismatchListDecoder_of_card_le m strat L ys e hcard i hi

-- GreedyBalance.lean

-- greedy_tail_step
example {z a M : ℝ} (hz : |z| ≤ M) (ha0 : 0 ≤ a) (haM : a ≤ M) :
    |z + a * signVal (greedyBit z)| ≤ M :=
  @FeedbackListDecoding.greedy_tail_step z a M hz ha0 haM

-- greedy_head_step
example {z M : ℝ} (hz : |z| ≤ 2 * M) :
    |z + M * signVal (greedyBit z)| ≤ M :=
  @FeedbackListDecoding.greedy_head_step z M hz

-- greedyFold_sum_eq
example {m : ℕ} :
    ∀ (xs : List (Fin m × ℝ)) (z : ℝ) (s : Fin m → Bool),
      (xs.map Prod.fst).Nodup →
      (greedyFold xs (z, s)).1 =
        z + (xs.map fun ia => ia.2 * signVal ((greedyFold xs (z, s)).2 ia.1)).sum :=
  @FeedbackListDecoding.greedyFold_sum_eq m

-- greedyFold_tail_bound
example {m : ℕ} (M : ℝ) :
    ∀ (xs : List (Fin m × ℝ)) (z : ℝ) (s : Fin m → Bool),
      |z| ≤ M →
      (∀ ia ∈ xs, 0 ≤ ia.2 ∧ ia.2 ≤ M) →
      |(greedyFold xs (z, s)).1| ≤ M :=
  @FeedbackListDecoding.greedyFold_tail_bound m M

-- greedyFold_head_bound
example {m : ℕ} (p : Fin m → ℝ) :
    ∀ (d : ℕ) (hd : d ≤ m) (z : ℝ) (s : Fin m → Bool),
      |z| ≤ (2 : ℝ) ^ d →
      (∀ j : Fin m, j.val < d → p j = (2 : ℝ) ^ j.val) →
      |(greedyFold (dyadicHeadList p d hd) (z, s)).1| ≤ 1 :=
  @FeedbackListDecoding.greedyFold_head_bound m p

-- greedyFold_append
example {m : ℕ} (xs ys : List (Fin m × ℝ)) (acc : ℝ × (Fin m → Bool)) :
    greedyFold (xs ++ ys) acc = greedyFold ys (greedyFold xs acc) :=
  @FeedbackListDecoding.greedyFold_append m xs ys acc

-- dyadicHeadList_fst
example {m : ℕ} (p : Fin m → ℝ) :
    ∀ (d : ℕ) (hd : d ≤ m),
      ((dyadicHeadList p d hd).map Prod.fst).Nodup ∧
      ∀ j : Fin m, j ∈ (dyadicHeadList p d hd).map Prod.fst ↔ j.val < d :=
  @FeedbackListDecoding.dyadicHeadList_fst m p

-- twoStageList_fst_nodup_and_mem
example {m : ℕ} (p : Fin m → ℝ) (d : ℕ) (hd : d ≤ m) :
    ((twoStageList p d hd).map Prod.fst).Nodup ∧
    ∀ j : Fin m, j ∈ (twoStageList p d hd).map Prod.fst :=
  @FeedbackListDecoding.twoStageList_fst_nodup_and_mem m p d hd

-- twoStageList_snd_eq
example {m : ℕ} (p : Fin m → ℝ) (d : ℕ) (hd : d ≤ m) :
    ∀ ia ∈ twoStageList p d hd, ia.2 = p ia.1 :=
  @FeedbackListDecoding.twoStageList_snd_eq m p d hd

-- abs_sum_greedySignsSorted_le_one
example {m : ℕ} (p : Fin m → ℝ) (d : ℕ) (hd : d ≤ m)
    (hhead : ∀ j : Fin m, j.val < d → p j = (2 : ℝ) ^ j.val)
    (htail : ∀ j : Fin m, d ≤ j.val → 0 ≤ p j ∧ p j ≤ (2 : ℝ) ^ d) :
    |∑ j : Fin m, p j * signVal (greedySignsSorted p d hd j)| ≤ 1 :=
  @FeedbackListDecoding.abs_sum_greedySignsSorted_le_one m p d hd hhead htail

-- HybridListPotential.lean

-- wSimplex_nonempty
example (L : ℕ) {m : ℕ} (hm : 0 < m) : (wSimplex L m).Nonempty :=
  @FeedbackListDecoding.wSimplex_nonempty L m hm

-- continuous_finset_sum_local
example {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) :=
  @FeedbackListDecoding.continuous_finset_sum_local α ι inferInstance s f hf

-- continuousOn_finset_sum_local
example {α ι : Type*} [TopologicalSpace α]
    {S : Set α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S :=
  @FeedbackListDecoding.continuousOn_finset_sum_local α ι inferInstance S s f hf

-- isCompact_wSimplex
example (L m : ℕ) : IsCompact (wSimplex L m) :=
  @FeedbackListDecoding.isCompact_wSimplex L m

-- regJ_eq_split
example {L m : ℕ} (lam A : ℝ) {p : Fin m → ℝ} (hp : p ∈ wSimplex L m) :
    regJ L lam A p =
      lam⁻¹ * ((∑ i : Fin m, p i * Real.log (p i)) -
        (totalWeight L : ℝ) * Real.log (totalWeight L : ℝ)) +
      (A / 2) * (∑ i : Fin m, (p i) ^ 2) :=
  @FeedbackListDecoding.regJ_eq_split L m lam A p hp

-- continuousOn_conjObj
example (L : ℕ) {m : ℕ} (lam A : ℝ) (u : Fin m → ℝ) :
    ContinuousOn (conjObj L lam A u) (wSimplex L m) :=
  @FeedbackListDecoding.continuousOn_conjObj L m lam A u

-- exists_maximizer_conjK
example (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u : Fin m → ℝ) :
    ∃ p ∈ wSimplex L m, conjObj L lam A u p = conjK L lam A u ∧
      ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p :=
  @FeedbackListDecoding.exists_maximizer_conjK L m hm lam A u

-- conjObj_le_conjK
example (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u : Fin m → ℝ)
    {q : Fin m → ℝ} (hq : q ∈ wSimplex L m) :
    conjObj L lam A u q ≤ conjK L lam A u :=
  @FeedbackListDecoding.conjObj_le_conjK L m hm lam A u q hq

-- conjK_add_const
example (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A c : ℝ) (u : Fin m → ℝ) :
    conjK L lam A (fun i => u i + c) = conjK L lam A u + (totalWeight L : ℝ) * c :=
  @FeedbackListDecoding.conjK_add_const L m hm lam A c u

-- conjK_sub_le_l1
example (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u u' : Fin m → ℝ) :
    conjK L lam A u' - conjK L lam A u ≤ (totalWeight L : ℝ) * ∑ i : Fin m, |u' i - u i| :=
  @FeedbackListDecoding.conjK_sub_le_l1 L m hm lam A u u'

-- continuous_conjK
example (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A : ℝ) :
    Continuous (conjK L (m := m) lam A) :=
  @FeedbackListDecoding.continuous_conjK L m hm lam A

-- perturb2_mem_wSimplex
example {L m : ℕ} {p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    {i j : Fin m} (hij : i ≠ j) {t : ℝ} (ht1 : -p i ≤ t) (ht2 : t ≤ p j) :
    perturb2 p i j t ∈ wSimplex L m :=
  @FeedbackListDecoding.perturb2_mem_wSimplex L m p hp i j hij t ht1 ht2

-- conjObj_perturb2_sub
example {L m : ℕ} (lam A : ℝ) (u : Fin m → ℝ) {p : Fin m → ℝ}
    (hp : p ∈ wSimplex L m) {i j : Fin m} (hij : i ≠ j) {t : ℝ}
    (ht1 : -p i ≤ t) (ht2 : t ≤ p j) :
    conjObj L lam A u (perturb2 p i j t) - conjObj L lam A u p =
      t * (u i - u j)
      - lam⁻¹ * (((p i + t) * Real.log (p i + t) - p i * Real.log (p i)) +
                 ((p j - t) * Real.log (p j - t) - p j * Real.log (p j)))
      - (A / 2) * (2 * t ^ 2 + 2 * t * (p i - p j)) :=
  @FeedbackListDecoding.conjObj_perturb2_sub L m lam A u p hp i j hij t ht1 ht2

-- maximizer_pos
example {L m : ℕ} {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    (hmax : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p) :
    ∀ i : Fin m, 0 < p i :=
  @FeedbackListDecoding.maximizer_pos L m lam A hlam hA u p hp hmax

-- maximizer_kkt
example {L m : ℕ} {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    (hmax : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p) :
    ∀ i j : Fin m,
      u i - lam⁻¹ * (Real.log (p i) + 1) - A * p i =
      u j - lam⁻¹ * (Real.log (p j) + 1) - A * p j :=
  @FeedbackListDecoding.maximizer_kkt L m lam A hlam hA u p hp hmax

-- klScalar_nonneg
example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ klScalar a b :=
  @FeedbackListDecoding.klScalar_nonneg a b ha hb

-- fenchel_klScalar
example {lam a b r : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) (hb : 0 < b) :
    a * r - lam⁻¹ * klScalar a b ≤ (b / lam) * (Real.exp (lam * r) - 1) :=
  @FeedbackListDecoding.fenchel_klScalar lam a b r hlam ha hb

-- bregman_conjObj_eq
example {L m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    (hmax : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p)
    {q : Fin m → ℝ} (hq : q ∈ wSimplex L m) (v : Fin m → ℝ) :
    conjObj L lam A (fun i => u i + v i) q - conjObj L lam A u p =
      (∑ i : Fin m, q i * v i)
      - lam⁻¹ * (∑ i : Fin m, klScalar (q i) (p i))
      - (A / 2) * (∑ i : Fin m, (q i - p i) ^ 2) :=
  @FeedbackListDecoding.bregman_conjObj_eq L m hm lam A hlam hA u p hp hmax q hq v

-- conjK_smooth
example {L m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    (heq : conjObj L lam A u p = conjK L lam A u)
    (hmax : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p)
    (v : Fin m → ℝ) :
    conjK L lam A (fun i => u i + v i) - conjK L lam A u ≤
      (∑ i : Fin m, p i * v i) + (1 / (2 * A)) * ∑ i : Fin m, (v i) ^ 2 :=
  @FeedbackListDecoding.conjK_smooth L m hm lam A hlam hA u p hp heq hmax v

-- conjK_step_split
example {L m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    (heq : conjObj L lam A u p = conjK L lam A u)
    (hmax : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p)
    (H : Finset (Fin m)) (s : Fin m → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1)
    (b : ℝ) (hb : b = 1 ∨ b = -1) :
    let B := Hᶜ
    let D := ∑ i ∈ H, p i * s i
    let T := ∑ i ∈ B, p i
    let z := ∑ i ∈ B, p i * s i
    conjK L lam A (fun i => u i + b * s i) - conjK L lam A u ≤
      b * D + (if T = 0 then 0 else
        (T / lam) * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam)) +
      (2 * (H.card : ℝ)) / A :=
  @FeedbackListDecoding.conjK_step_split L m hm lam A hlam hA u p hp heq hmax H s hs b hb

-- sortedDesc_zero_ge
example {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (i : Fin m) :
    x i ≤ sortedDesc x ⟨0, hm⟩ :=
  @FeedbackListDecoding.sortedDesc_zero_ge m hm x i

-- sortedDesc_eq_of_antitone_perm
example {m : ℕ} (y : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (hanti : Antitone (fun k => y (σ k))) :
    ∀ k : Fin m, sortedDesc y k = y (σ k) :=
  @FeedbackListDecoding.sortedDesc_eq_of_antitone_perm m y σ hanti

-- continuous_sortedDesc
example {m : ℕ} (k : Fin m) : Continuous (fun y : Fin m → ℝ => sortedDesc y k) :=
  @FeedbackListDecoding.continuous_sortedDesc m k

-- dyadicW_nonneg
example (L k : ℕ) : 0 ≤ dyadicW L k :=
  @FeedbackListDecoding.dyadicW_nonneg L k

-- sum_dyadicW_eq
example {L m : ℕ} (hm : L + 1 ≤ m) :
    ∑ k : Fin m, dyadicW L k.val = (totalWeight L : ℝ) :=
  @FeedbackListDecoding.sum_dyadicW_eq L m hm

-- dyadicOrderPotH_mono
example (L : ℕ) {m : ℕ} {y z : Fin m → ℝ} (hyz : ∀ i, y i ≤ z i) :
    dyadicOrderPotH L y ≤ dyadicOrderPotH L z :=
  @FeedbackListDecoding.dyadicOrderPotH_mono L m y z hyz

-- dyadicOrderPotH_add_const
example {L m : ℕ} (hm : L + 1 ≤ m) (y : Fin m → ℝ) (c : ℝ) :
    dyadicOrderPotH L (fun i => y i + c) = dyadicOrderPotH L y + (totalWeight L : ℝ) * c :=
  @FeedbackListDecoding.dyadicOrderPotH_add_const L m hm y c

-- continuous_dyadicOrderPotH
example (L m : ℕ) : Continuous (dyadicOrderPotH L (m := m)) :=
  @FeedbackListDecoding.continuous_dyadicOrderPotH L m

-- totalWeight_mul_sortedDesc_le_dyadicOrderPotH
example {L m : ℕ} (hm : L + 1 ≤ m) (x : Fin m → ℝ) :
    (totalWeight L : ℝ) * sortedDesc x ⟨L, hm⟩ ≤ dyadicOrderPotH L x :=
  @FeedbackListDecoding.totalWeight_mul_sortedDesc_le_dyadicOrderPotH L m hm x

-- conjK_ge_neg_half_A_W_sq
example {L m : ℕ} (hm : 0 < m) (lam A : ℝ) {u : Fin m → ℝ}
    {i₀ : Fin m} (hi₀ : u i₀ = 0) :
    -((A / 2) * (totalWeight L : ℝ) ^ 2) ≤ conjK L lam A u :=
  @FeedbackListDecoding.conjK_ge_neg_half_A_W_sq L m hm lam A u i₀ hi₀

-- exists_minimizer_listHybridPot
example {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (x : Fin m → ℝ) :
    ∃ y : Fin m → ℝ,
      dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i) = listHybridPot L lam A x ∧
      ∀ z : Fin m → ℝ, dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i) ≤
        dyadicOrderPotH L z + conjK L lam A (fun i => x i - z i) :=
  @FeedbackListDecoding.exists_minimizer_listHybridPot L m hm lam A hlam hA x

-- listHybridPot_le
example {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (x y : Fin m → ℝ) :
    listHybridPot L lam A x ≤ dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i) :=
  @FeedbackListDecoding.listHybridPot_le L m hm lam A hlam hA x y

-- listHybridPot_zero_le
example {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) :
    listHybridPot L lam A (fun _ : Fin m => (0 : ℝ)) ≤
        ((totalWeight L : ℝ) / lam) * Real.log (m : ℝ) :=
  @FeedbackListDecoding.listHybridPot_zero_le L m hm lam A hlam hA

-- dyadicOrderPotH_le_listHybridPot
example {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (x : Fin m → ℝ) :
    dyadicOrderPotH L x - (A / 2) * (totalWeight L : ℝ) ^ 2 ≤ listHybridPot L lam A x :=
  @FeedbackListDecoding.dyadicOrderPotH_le_listHybridPot L m hm lam A hlam hA x

-- dyadicOrderPotH_tie_block_bounds
example {L m : ℕ} (y : Fin m → ℝ) (i : Fin m) :
    ∃ a b : Fin m,
      sortedDesc y a = y i ∧ sortedDesc y b = y i ∧
      (∀ k : Fin m, sortedDesc y k = y i → a ≤ k ∧ k ≤ b) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ h : ℝ, 0 < h → h ≤ δ →
          dyadicOrderPotH L (Function.update y i (y i + h)) =
              dyadicOrderPotH L y + dyadicW L a.val * h) ∧
        (∀ h : ℝ, 0 < h → h ≤ δ →
          dyadicOrderPotH L (Function.update y i (y i - h)) =
              dyadicOrderPotH L y - dyadicW L b.val * h) :=
  @FeedbackListDecoding.dyadicOrderPotH_tie_block_bounds L m y i

-- minimizer_dyadic_structure
example {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) {x y p : Fin m → ℝ}
    (hy_min : ∀ z : Fin m → ℝ, dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i) ≤
        dyadicOrderPotH L z + conjK L lam A (fun i => x i - z i))
    (hp : p ∈ wSimplex L m)
    (hp_eq : conjObj L lam A (fun i => x i - y i) p = conjK L lam A (fun i => x i - y i))
    (hp_max : ∀ q ∈ wSimplex L m, conjObj L lam A (fun i => x i - y i) q ≤
        conjObj L lam A (fun i => x i - y i) p) :
    ∃ d : ℕ, d ≤ L ∧
      (∀ k : Fin m, k.val < d → p (descPerm y k) = (2 : ℝ) ^ k.val) ∧
      (∀ k : Fin m, d ≤ k.val → 0 ≤ p (descPerm y k) ∧ p (descPerm y k) ≤ (2 : ℝ) ^ d) :=
  @FeedbackListDecoding.minimizer_dyadic_structure L m hm lam A hlam hA x y p hy_min hp hp_eq hp_max

-- exists_signs_near_target
example {m : ℕ} (B : Finset (Fin m)) (w : Fin m → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hw0 : ∀ i ∈ B, 0 ≤ w i) (hwη : ∀ i ∈ B, w i ≤ η)
    (zStar : ℝ) (hz1 : -(∑ i ∈ B, w i) ≤ zStar) (hz2 : zStar ≤ ∑ i ∈ B, w i) :
    ∃ s : Fin m → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ |(∑ i ∈ B, w i * s i) - zStar| ≤ η :=
  @FeedbackListDecoding.exists_signs_near_target m B w η hη hw0 hwη zStar hz1 hz2

-- light_cancel_bound_W
example {lam D T W z η : ℝ} (hlam : 0 < lam) (hD0 : 0 ≤ D)
    (hTD : D ≤ T) (hTpos : 0 < T) (hTW : T ≤ W)
    (hz_abs : |z| ≤ T) (hdist : |z - (-T * (Real.tanh (lam * D / T) / Real.tanh lam))| ≤ η)
    (b : ℝ) (hb : b = 1 ∨ b = -1) :
    b * D + (T / lam) * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam) ≤
      (W / lam) * Real.log (Real.cosh lam) + (Real.exp lam * Real.sinh lam / lam) * η :=
  @FeedbackListDecoding.light_cancel_bound_W lam D T W z η hlam hD0 hTD hTpos hTW hz_abs hdist b hb

-- listHybridPot_step
example {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) (x : Fin m → ℝ) :
    let W : ℝ := (totalWeight L : ℝ)
    let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
    ∃ s_b : Fin m → Bool, ∀ b : Bool,
      listHybridPot L lam A (fun i => x i + signVal b * signVal (s_b i)) -
        listHybridPot L lam A x ≤
      max 1 (W * Real.log (Real.cosh lam) / lam) + 2 * W / (A * η) + K_lam * η :=
  @FeedbackListDecoding.listHybridPot_step L m hm lam A η hlam hA hη0 hη1 x

-- Main.lean

-- optRadius_one
example : optRadius 1 = 1 / 3 :=
  @FeedbackListDecoding.optRadius_one

-- optRadius_two
example : optRadius 2 = 3 / 7 :=
  @FeedbackListDecoding.optRadius_two

-- optRadius_three
example : optRadius 3 = 7 / 15 :=
  @FeedbackListDecoding.optRadius_three

-- optRadius_four
example : optRadius 4 = 15 / 31 :=
  @FeedbackListDecoding.optRadius_four

-- klBern_pos
example {e ρ : ℝ} (he0 : 0 ≤ e) (heρ : e < ρ) (hρ1 : ρ < 1) :
    0 < klBern e ρ :=
  @FeedbackListDecoding.klBern_pos e ρ he0 heρ hρ1

-- exact_list_decoding_radius
example {L : ℕ} (hL : 1 ≤ L) :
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
  @FeedbackListDecoding.exact_list_decoding_radius L hL

-- Potential.lean

-- sinh_nonneg_of_nonneg
example {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t :=
  @FeedbackListDecoding.sinh_nonneg_of_nonneg t ht

-- sortedDesc_antitone
example {m : ℕ} (x : Fin m → ℝ) : Antitone (sortedDesc x) :=
  @FeedbackListDecoding.sortedDesc_antitone m x

-- antitone_le_of_perm_le
example {m : ℕ} {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) (π : Equiv.Perm (Fin m))
    (hle : ∀ j, a j ≤ b (π j)) :
    ∀ k : Fin m, a k ≤ b k :=
  @FeedbackListDecoding.antitone_le_of_perm_le m a b ha hb π hle

-- antitone_eq_of_perm
example {m : ℕ} {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) (π : Equiv.Perm (Fin m))
    (heq : ∀ j, a j = b (π j)) :
    a = b :=
  @FeedbackListDecoding.antitone_eq_of_perm m a b ha hb π heq

-- sortedDesc_comp_perm
example {m : ℕ} (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    sortedDesc (x ∘ τ) = sortedDesc x :=
  @FeedbackListDecoding.sortedDesc_comp_perm m x τ

-- sortedDesc_of_antitone
example {m : ℕ} {x : Fin m → ℝ} (hx : Antitone x) :
    sortedDesc x = x :=
  @FeedbackListDecoding.sortedDesc_of_antitone m x hx

-- sortedDesc_mono
example {m : ℕ} {x y : Fin m → ℝ} (hxy : ∀ i, x i ≤ y i) :
    ∀ k : Fin m, sortedDesc x k ≤ sortedDesc y k :=
  @FeedbackListDecoding.sortedDesc_mono m x y hxy

-- sortedDesc_add_const
example {m : ℕ} (x : Fin m → ℝ) (c : ℝ) :
    sortedDesc (fun i => x i + c) = fun j => sortedDesc x j + c :=
  @FeedbackListDecoding.sortedDesc_add_const m x c

-- sortedDesc_zero
example {m : ℕ} : sortedDesc (fun _ : Fin m => (0 : ℝ)) = fun _ => 0 :=
  @FeedbackListDecoding.sortedDesc_zero m

-- card_filter_gt_le_of_sortedDesc_le
example {m : ℕ} (x : Fin m → ℝ) (L : ℕ) (hm : L + 1 ≤ m)
    {M : ℝ} (hM : sortedDesc x ⟨L, by omega⟩ ≤ M) :
    (Finset.univ.filter fun i : Fin m => M < x i).card ≤ L :=
  @FeedbackListDecoding.card_filter_gt_le_of_sortedDesc_le m x L hm M hM

-- orderWeight_nonneg
example (L j : ℕ) : 0 ≤ orderWeight L j :=
  @FeedbackListDecoding.orderWeight_nonneg L j

-- sum_orderWeight
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) :
    ∑ j : Fin m, orderWeight L j.val = (totalWeight L : ℝ) :=
  @FeedbackListDecoding.sum_orderWeight m L hm

-- dyadicOrderPot_comp_perm
example {m : ℕ} (L : ℕ) (y : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    dyadicOrderPot L (y ∘ τ) = dyadicOrderPot L y :=
  @FeedbackListDecoding.dyadicOrderPot_comp_perm m L y τ

-- dyadicOrderPot_of_antitone
example {m : ℕ} (L : ℕ) {y : Fin m → ℝ} (hy : Antitone y) :
    dyadicOrderPot L y = ∑ j : Fin m, orderWeight L j.val * y j :=
  @FeedbackListDecoding.dyadicOrderPot_of_antitone m L y hy

-- dyadicOrderPot_mono
example {m : ℕ} (L : ℕ) {x y : Fin m → ℝ} (hxy : ∀ i, x i ≤ y i) :
    dyadicOrderPot L x ≤ dyadicOrderPot L y :=
  @FeedbackListDecoding.dyadicOrderPot_mono m L x y hxy

-- dyadicOrderPot_add_const
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (y : Fin m → ℝ) (c : ℝ) :
    dyadicOrderPot L (fun i => y i + c) = dyadicOrderPot L y + (totalWeight L : ℝ) * c :=
  @FeedbackListDecoding.dyadicOrderPot_add_const m L hm y c

-- dyadicOrderPot_zero
example {m : ℕ} (L : ℕ) :
    dyadicOrderPot L (fun _ : Fin m => (0 : ℝ)) = 0 :=
  @FeedbackListDecoding.dyadicOrderPot_zero m L

-- totalWeight_mul_kth_le_dyadicOrderPot
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (y : Fin m → ℝ) :
    (totalWeight L : ℝ) * sortedDesc y ⟨L, by omega⟩ ≤ dyadicOrderPot L y :=
  @FeedbackListDecoding.totalWeight_mul_kth_le_dyadicOrderPot m L hm y

-- lseSmooth_comp_perm
example {m : ℕ} (L : ℕ) (β : ℝ) (u : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    lseSmooth L β (u ∘ τ) = lseSmooth L β u :=
  @FeedbackListDecoding.lseSmooth_comp_perm m L β u τ

-- lseSmooth_zero
example {m : ℕ} (hm : 0 < m) (L : ℕ) (β : ℝ) :
    lseSmooth L β (fun _ : Fin m => (0 : ℝ)) = 0 :=
  @FeedbackListDecoding.lseSmooth_zero m hm L β

-- lseSmooth_sub_const
example {m : ℕ} (hm : 0 < m) (L : ℕ) {β : ℝ} (hβ : 0 < β)
    (u : Fin m → ℝ) (c : ℝ) :
    lseSmooth L β (fun i => u i - c) = lseSmooth L β u - (totalWeight L : ℝ) * c :=
  @FeedbackListDecoding.lseSmooth_sub_const m hm L β hβ u c

-- infConvObj_shift
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x y : Fin m → ℝ) (c : ℝ) :
    infConvObj L β x (fun i => y i + c) = infConvObj L β x y :=
  @FeedbackListDecoding.infConvObj_shift m L hm β hβ x y c

-- infConvObj_ge_self_sub
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x y : Fin m → ℝ) :
    dyadicOrderPot L x - (totalWeight L : ℝ) * β * Real.log (m : ℝ) ≤ infConvObj L β x y :=
  @FeedbackListDecoding.infConvObj_ge_self_sub m L hm β hβ x y

-- infConvObj_bddBelow
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) :
    BddBelow (Set.range (infConvObj L β x)) :=
  @FeedbackListDecoding.infConvObj_bddBelow m L hm β hβ x

-- smoothPot_le_obj
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x y : Fin m → ℝ) :
    smoothPot L β x ≤ infConvObj L β x y :=
  @FeedbackListDecoding.smoothPot_le_obj m L hm β hβ x y

-- smoothPot_le_self
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β) (x : Fin m → ℝ) :
    smoothPot L β x ≤ dyadicOrderPot L x :=
  @FeedbackListDecoding.smoothPot_le_self m L hm β hβ x

-- smoothPot_ge_self_sub
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) :
    dyadicOrderPot L x - (totalWeight L : ℝ) * β * Real.log (m : ℝ) ≤ smoothPot L β x :=
  @FeedbackListDecoding.smoothPot_ge_self_sub m L hm β hβ x

-- smoothPot_zero_le_zero
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    smoothPot L β (fun _ : Fin m => (0 : ℝ)) ≤ 0 :=
  @FeedbackListDecoding.smoothPot_zero_le_zero m L hm β hβ

-- smoothPot_comp_perm
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    smoothPot L β (x ∘ τ) = smoothPot L β x :=
  @FeedbackListDecoding.smoothPot_comp_perm m L hm β hβ x τ

-- lseSmooth_antitone_beta
example {m : ℕ} (hm : 0 < m) (L : ℕ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) (u : Fin m → ℝ) :
    lseSmooth L β₂ u ≤ lseSmooth L β₁ u :=
  @FeedbackListDecoding.lseSmooth_antitone_beta m hm L β₁ β₂ hβ₁ hle u

-- smoothPot_antitone_beta
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) (x : Fin m → ℝ) :
    smoothPot L β₂ x ≤ smoothPot L β₁ x :=
  @FeedbackListDecoding.smoothPot_antitone_beta m L hm β₁ β₂ hβ₁ hle x

-- expVec_pos
example {m : ℕ} (β : ℝ) (x : Fin m → ℝ) (k : Fin m) : 0 < expVec β x k :=
  @FeedbackListDecoding.expVec_pos m β x k

-- expVec_antitone
example {m : ℕ} {β : ℝ} (hβ : 0 < β) {x : Fin m → ℝ} (hx : Antitone x) :
    Antitone (expVec β x) :=
  @FeedbackListDecoding.expVec_antitone m β hβ x hx

-- remWeight_zero
example (L : ℕ) : remWeight L 0 = (totalWeight L : ℝ) :=
  @FeedbackListDecoding.remWeight_zero L

-- remWeight_eq_add
example {L j : ℕ} :
    remWeight L j = remWeight L (j + 1) + (2 : ℝ) ^ j :=
  @FeedbackListDecoding.remWeight_eq_add L j

-- remWeight_at_L
example (L : ℕ) : remWeight L L = (2 : ℝ) ^ L :=
  @FeedbackListDecoding.remWeight_at_L L

-- remWeight_pos
example {L j : ℕ} (hj : j ≤ L) : 0 < remWeight L j :=
  @FeedbackListDecoding.remWeight_pos L j hj

-- tailSum_pos
example {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) {j : ℕ} (hj : j < m) :
    0 < tailSum v j :=
  @FeedbackListDecoding.tailSum_pos m v hv j hj

-- tailSum_split
example {m : ℕ} (v : Fin m → ℝ) {j : ℕ} (hj : j < m) :
    tailSum v j = v ⟨j, hj⟩ + tailSum v (j + 1) :=
  @FeedbackListDecoding.tailSum_split m v j hj

-- peelDepthAux_le_L
example {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m)
    (j : ℕ) (hj : j ≤ L) :
    peelDepthAux L v hm j hj ≤ L :=
  @FeedbackListDecoding.peelDepthAux_le_L m L v hm j hj

-- peelDepth_le_L
example {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m) :
    peelDepth L v hm ≤ L :=
  @FeedbackListDecoding.peelDepth_le_L m L v hm

-- peelDepth_lt_m
example {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m) :
    peelDepth L v hm < m :=
  @FeedbackListDecoding.peelDepth_lt_m m L v hm

-- peelDepthAux_spec
example {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m)
    (hv : ∀ i, 0 < v i) (j : ℕ) (hj : j ≤ L) :
    j ≤ peelDepthAux L v hm j hj ∧
    (∀ (k : ℕ) (hk : k < peelDepthAux L v hm j hj), j ≤ k →
      (2 : ℝ) ^ k * tailSum v k <
        remWeight L k * v ⟨k, lt_of_lt_of_le hk
            (le_trans (peelDepthAux_le_L L v hm j hj) (by omega))⟩) ∧
    remWeight L (peelDepthAux L v hm j hj) *
      v ⟨peelDepthAux L v hm j hj, lt_of_le_of_lt (peelDepthAux_le_L L v hm j hj) (by omega)⟩ ≤
      (2 : ℝ) ^ (peelDepthAux L v hm j hj) * tailSum v (peelDepthAux L v hm j hj) :=
  @FeedbackListDecoding.peelDepthAux_spec m L v hm hv j hj

-- peelDepth_spec
example {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m)
    (hv : ∀ i, 0 < v i) :
    (∀ (k : ℕ) (hk : k < peelDepth L v hm),
      (2 : ℝ) ^ k * tailSum v k <
        remWeight L k * v ⟨k, lt_trans hk (peelDepth_lt_m L v hm)⟩) ∧
    remWeight L (peelDepth L v hm) * v ⟨peelDepth L v hm, peelDepth_lt_m L v hm⟩ ≤
      (2 : ℝ) ^ (peelDepth L v hm) * tailSum v (peelDepth L v hm) :=
  @FeedbackListDecoding.peelDepth_spec m L v hm hv

noncomputable def baseline_peelWeightsSorted {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (β : ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  let v := expVec β x
  let d := peelDepth L v hm
  if i.val < d then (2 : ℝ) ^ i.val else remWeight L d * v i / tailSum v d

example : @peelWeightsSorted = @baseline_peelWeightsSorted := rfl

-- peelWeightsSorted_props
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    {x : Fin m → ℝ} (hx : Antitone x) :
    let d := peelDepth L (expVec β x) hm
    let p := peelWeightsSorted L hm β x
    d ≤ L ∧
    (∀ i, 0 < p i) ∧
    (∑ i : Fin m, p i = (totalWeight L : ℝ)) ∧
    (∀ i : Fin m, i.val < d → p i = (2 : ℝ) ^ i.val) ∧
    (∀ i : Fin m, d ≤ i.val → p i ≤ (2 : ℝ) ^ d) :=
  @FeedbackListDecoding.peelWeightsSorted_props m L hm β hβ x hx

-- sum_exp_sortedDesc_le
example {m : ℕ} {β : ℝ} (hβ : 0 < β) {x : Fin m → ℝ}
    (hx : Antitone x) (v : Fin m → ℝ) :
    ∑ i : Fin m, Real.exp ((x i - sortedDesc v i) / β) ≤
      ∑ i : Fin m, Real.exp ((x i - v i) / β) :=
  @FeedbackListDecoding.sum_exp_sortedDesc_le m β hβ x hx v

-- sum_mul_eq_sum_partial_diff
example {m : ℕ} (hm : 0 < m) (a b : Fin m → ℝ)
    (hsum : ∑ i : Fin m, a i = 0) :
    ∑ i : Fin m, a i * b i =
      ∑ j : Fin (m - 1),
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val), a i) *
        (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩) :=
  @FeedbackListDecoding.sum_mul_eq_sum_partial_diff m hm a b hsum

-- peelMinimizerSorted_spec
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    {x : Fin m → ℝ} (hx : Antitone x) :
    let d := peelDepth L (expVec β x) hm
    let yStar := peelMinimizerSorted L hm β x
    Antitone yStar ∧
    (∀ i j : Fin m, d ≤ i.val → d ≤ j.val → yStar i = yStar j) ∧
    smoothPot L β x = infConvObj L β x yStar :=
  @FeedbackListDecoding.peelMinimizerSorted_spec m L hm β hβ x hx

noncomputable def baseline_peelingSign {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (β : ℝ) (x : Fin m → ℝ) :
    Fin m → Bool :=
  let σ := descPerm x
  let xSort := sortedDesc x
  let d := peelDepth L (expVec β xSort) hm
  let hd : d ≤ m := le_trans (peelDepth_le_L L (expVec β xSort) hm) (by omega)
  let pSort := peelWeightsSorted L hm β xSort
  let sSort := greedySignsSorted pSort d hd
  fun i => sSort (σ.symm i)

example : @peelingSign = @baseline_peelingSign := rfl

noncomputable def baseline_peelingDelta {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m)
    (β : ℝ) (x : Fin m → ℝ) : ℝ :=
  let xSort := sortedDesc x
  let d := peelDepth L (expVec β xSort) hm
  let hd : d ≤ m := le_trans (peelDepth_le_L L (expVec β xSort) hm) (by omega)
  let pSort := peelWeightsSorted L hm β xSort
  ∑ j : Fin m, pSort j * signVal (greedySignsSorted pSort d hd j)

example : @peelingDelta = @baseline_peelingDelta := rfl

-- abs_peelingDelta_le_one
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) :
    |peelingDelta L hm β x| ≤ 1 :=
  @FeedbackListDecoding.abs_peelingDelta_le_one m L hm β hβ x

-- exp_mul_signVal
example (α : ℝ) (b : Bool) :
    Real.exp (signVal b * α) = Real.cosh α + signVal b * Real.sinh α :=
  @FeedbackListDecoding.exp_mul_signVal α b

-- smoothPot_step_exact
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) (b : Bool) :
    let s := peelingSign L hm β x
    let δ := peelingDelta L hm β x
    smoothPot L β (fun i => x i + signVal b * signVal (s i)) - smoothPot L β x ≤
      (totalWeight L : ℝ) * β *
        Real.log (Real.cosh (1 / β) + (signVal b * δ / (totalWeight L : ℝ)) * Real.sinh (1 / β)) :=
  @FeedbackListDecoding.smoothPot_step_exact m L hm β hβ x b

-- log_cosh_add_mul_sinh_le
example {α u : ℝ} (hα : 0 ≤ α) (hu : |u| ≤ 1) :
    Real.log (Real.cosh α + u * Real.sinh α) ≤ u * α + α ^ 2 / 2 :=
  @FeedbackListDecoding.log_cosh_add_mul_sinh_le α u hα hu

-- smoothPot_step_quad
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) (b : Bool) :
    let s := peelingSign L hm β x
    let δ := peelingDelta L hm β x
    smoothPot L β (fun i => x i + signVal b * signVal (s i)) - smoothPot L β x ≤
      signVal b * δ + (totalWeight L : ℝ) / (2 * β) :=
  @FeedbackListDecoding.smoothPot_step_quad m L hm β hβ x b

-- RandomNoise.lean

def baseline_finSuccBoolEquiv (k : ℕ) : (Fin (k + 1) → Bool) ≃ (Fin k → Bool) × Bool where
  toFun y := (Fin.init y, y (Fin.last k))
  invFun p := Fin.snoc p.1 p.2
  left_inv y := Fin.snoc_init_self y
  right_inv p := by
    ext i
    · simp [Fin.init]
    · simp

example : @finSuccBoolEquiv = @baseline_finSuccBoolEquiv := rfl

-- sum_fin_succ_bool
example {k : ℕ} (F : (Fin (k + 1) → Bool) → ℝ) :
    ∑ y : Fin (k + 1) → Bool, F y =
      ∑ y₀ : Fin k → Bool, (F (Fin.snoc y₀ false) + F (Fin.snoc y₀ true)) :=
  @FeedbackListDecoding.sum_fin_succ_bool k F

-- list_ofFn_snoc
example {k : ℕ} (y₀ : Fin k → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y₀ b) = List.ofFn y₀ ++ [b] :=
  @FeedbackListDecoding.list_ofFn_snoc k y₀ b

-- bscTranscriptProb_nonneg
example {m N : ℕ} (strat : FeedbackStrategy m)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (i : Fin m) (y : Fin N → Bool) :
    0 ≤ bscTranscriptProb strat p i y :=
  @FeedbackListDecoding.bscTranscriptProb_nonneg m N strat p hp0 hp1 i y

-- sum_bscTranscriptProb_eq_one
example {m : ℕ} (strat : FeedbackStrategy m)
    (p : ℝ) (i : Fin m) :
    ∀ N : ℕ, ∑ y : Fin N → Bool, bscTranscriptProb strat p i y = 1 :=
  @FeedbackListDecoding.sum_bscTranscriptProb_eq_one m strat p i

-- bscTheta_pos
example {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : 0 < bscTheta p :=
  @FeedbackListDecoding.bscTheta_pos p hp0 hp

-- bscTranscriptProb_eq_exp_mismatch
example {m N : ℕ} (strat : FeedbackStrategy m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : Fin m) (y : Fin N → Bool) :
    bscTranscriptProb strat p i y =
      (1 - p) ^ N * Real.exp (-2 * bscTheta p * (mismatchCount strat (List.ofFn y) i : ℝ)) :=
  @FeedbackListDecoding.bscTranscriptProb_eq_exp_mismatch m N strat p hp0 hp1 i y

-- bscTranscriptProb_eq_exp_centered
example {m N : ℕ} (strat : FeedbackStrategy m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (i : Fin m) (y : Fin N → Bool) :
    bscTranscriptProb strat p i y =
      (p * (1 - p)) ^ ((N : ℝ) / 2) *
        Real.exp (bscTheta p * centeredState strat (List.ofFn y) i) :=
  @FeedbackListDecoding.bscTranscriptProb_eq_exp_centered m N strat p hp0 hp1 i y

-- two_sqrt_cosh_eq_bscBase
example (L : ℕ) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    2 * Real.sqrt (p * (1 - p)) * Real.cosh (bscTheta p / (totalWeight L : ℝ)) =
      p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
      p ^ (1 - optRadius L) * (1 - p) ^ optRadius L :=
  @FeedbackListDecoding.two_sqrt_cosh_eq_bscBase L p hp0 hp1

-- fixedBeta_smoothPot_le_mart
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (ys : List Bool) :
    smoothPot L β (centeredState (scheduleStrategy L hm (fun _ => β)) ys) ≤
      fixedBetaMartSumRev L hm β ys.reverse +
        (ys.length : ℝ) * ((totalWeight L : ℝ) / (2 * β)) :=
  @FeedbackListDecoding.fixedBeta_smoothPot_le_mart m L hm β hβ ys

-- cosh_le_cosh_of_abs_le
example {x y : ℝ} (h : |x| ≤ y) : Real.cosh x ≤ Real.cosh y :=
  @FeedbackListDecoding.cosh_le_cosh_of_abs_le x y h

-- sum_exp_fixedBetaMartSum_le
example {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β c : ℝ}
    (hβ : 0 < β) (hc : 0 ≤ c) :
    ∀ N : ℕ,
      ∑ y : Fin N → Bool, Real.exp (c * fixedBetaMartSumRev L hm β (List.ofFn y).reverse) ≤
        (2 * Real.cosh c) ^ N :=
  @FeedbackListDecoding.sum_exp_fixedBetaMartSum_le m L hm β c hβ hc

-- bsc_list_decoding_achievability
example {L m N : ℕ} (hL : 1 ≤ L) (hm : L + 1 ≤ m)
    (hN : 1 ≤ N) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (i : Fin m) :
    let strat := universalBscStrategy L hm N
    let dec := minMismatchListDecoder strat L
    bscMissProb (N := N) strat dec p i ≤
      Real.exp (bscTheta p * Real.sqrt (2 * (N : ℝ) * Real.log (m : ℝ))) *
        (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
          p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N :=
  @FeedbackListDecoding.bsc_list_decoding_achievability L m N hL hm hN p hp0 hp i

-- runNoisyVirtualAdv_len
example {m : ℕ} (strat : FeedbackStrategy m) (theta : ℤ) (N : ℕ)
    (initSt : VirtualAdvState m) :
    ∀ (k : ℕ) (ξ : Fin k → Bool), (runNoisyVirtualAdv strat theta N initSt k ξ).1.length = k :=
  @FeedbackListDecoding.runNoisyVirtualAdv_len m strat theta N initSt

-- runNoisyVirtualAdv_inj
example {m : ℕ} (strat : FeedbackStrategy m) (theta : ℤ) (N : ℕ)
    (initSt : VirtualAdvState m) :
    ∀ (k : ℕ), Function.Injective fun ξ : Fin k → Bool =>
      (runNoisyVirtualAdv strat theta N initSt k ξ).1 :=
  @FeedbackListDecoding.runNoisyVirtualAdv_inj m strat theta N initSt

-- runNoisyVirtualAdv_inv
example {m : ℕ} (strat : FeedbackStrategy m)
    {S0 : Finset (Fin m)} {L N : ℕ} {theta : ℤ} {initSt : VirtualAdvState m}
    (hinit : VirtualAdvInv S0 L theta N initSt) :
    ∀ (k : ℕ), k ≤ N → ∀ (ξ : Fin k → Bool),
      VirtualAdvInv S0 L theta (N - k) (runNoisyVirtualAdv strat theta N initSt k ξ).2 :=
  @FeedbackListDecoding.runNoisyVirtualAdv_inv m strat S0 L N theta initSt hinit

-- noiseProb_pos
example {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ (k : ℕ) (ξ : Fin k → Bool), 0 < noiseProb z k ξ :=
  @FeedbackListDecoding.noiseProb_pos z hz0 hz1

-- sum_noiseProb
example (z : ℝ) :
    ∀ k : ℕ, ∑ ξ : Fin k → Bool, noiseProb z k ξ = 1 :=
  @FeedbackListDecoding.sum_noiseProb z

-- neg_sum_noiseProb_log
example {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    ∀ k : ℕ,
      -∑ ξ : Fin k → Bool, noiseProb z k ξ * Real.log (noiseProb z k ξ) =
        (k : ℝ) * (-z * Real.log z - (1 - z) * Real.log (1 - z)) :=
  @FeedbackListDecoding.neg_sum_noiseProb_log z hz0 hz1

-- martDiff_moments
example {m : ℕ} (strat : FeedbackStrategy m) (theta : ℤ) (N : ℕ)
    (initSt : VirtualAdvState m) (h0 : ∀ i, initSt.counts i = 0) (z : ℝ) (i : Fin m) :
    ∀ k : ℕ,
      (∑ ξ : Fin k → Bool, noiseProb z k ξ * martDiff strat theta N initSt z i k ξ = 0) ∧
      (∑ ξ : Fin k → Bool, noiseProb z k ξ * (martDiff strat theta N initSt z i k ξ) ^ 2 =
        (k : ℝ) * z * (1 - z)) :=
  @FeedbackListDecoding.martDiff_moments m strat theta N initSt h0 z i

-- exists_missed_le_kthMismatchIn
example {m : ℕ} (strat : FeedbackStrategy m)
    (S0 : Finset (Fin m)) (L : ℕ) (hL : L < S0.card)
    (dec : ListDecoder m) (ys : List Bool) (hdec : (dec ys).card ≤ L) :
    ∃ i ∈ S0, i ∉ dec ys ∧ mismatchCount strat ys i ≤ kthMismatchIn strat S0 L hL ys :=
  @FeedbackListDecoding.exists_missed_le_kthMismatchIn m strat S0 L hL dec ys hdec

-- kthMismatchIn_le_of_card_ge
example {m : ℕ} (strat : FeedbackStrategy m)
    (S0 : Finset (Fin m)) (L : ℕ) (hL : L < S0.card) (ys : List Bool) {M : ℝ}
    (hcard : L + 1 ≤ (S0.filter fun i => (mismatchCount strat ys i : ℝ) ≤ M).card) :
    (kthMismatchIn strat S0 L hL ys : ℝ) ≤ M :=
  @FeedbackListDecoding.kthMismatchIn_le_of_card_ge m strat S0 L hL ys M hcard

-- bsc_list_decoding_converse
example {L m N : ℕ} (hm : totalWeight L ≤ m)
    {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2)
    (strat : FeedbackStrategy m) (dec : ListDecoder m)
    (hdec : ∀ ys, ys.length = N → (dec ys).card ≤ L) :
    ∃ i : Fin m,
      (1 / (totalWeight L : ℝ)) *
        Real.exp (-2 * bscTheta p * (Real.sqrt ((totalWeight L : ℝ) * (N : ℝ)) + 1)) *
        (p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
          p ^ (1 - optRadius L) * (1 - p) ^ optRadius L) ^ N ≤
      bscMissProb (N := N) strat dec p i :=
  @FeedbackListDecoding.bsc_list_decoding_converse L m N hm p hp0 hp strat dec hdec

end FeedbackListDecoding
