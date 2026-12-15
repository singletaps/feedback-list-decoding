module

public import FeedbackListDecoding.HybridListPotential

/-!
# Positive-Rate Adversarial List-Decoding Capacity: Achievability & Main Theorem (G4L-CAPACITY)

This module assembles Lemma 6 (`listHybridPot_step`) into a deterministic fixed-length
causal feedback strategy `hybridListStrategy`, proves the finite-blocklength guarantee
**Equation (13)** (`hybrid_list_finite_bound`), deduces asymptotic achievability
`list_capacity_achievability`, and combines it with `list_capacity_converse` and
`optListCapacity_eq_piecewise` to prove **Equations (1)–(2)** (`exact_list_decoding_capacity`)
for every fixed list size `L ≥ 1` and every error fraction `0 < e < ρ_L`.
-/

@[expose] public section

namespace FeedbackListDecoding

open scoped BigOperators

/-! ### 1. Deterministic Hybrid-Potential Strategy & Finite-Length Bound (Eq. (13)) -/

/-- Deterministic single-step action rule extracted from `listHybridPot_step`.
Keeping `Classical.choose` behind a dedicated `noncomputable def` avoids `whnf` unfolding
the proof term during recursive state rewrites. -/
noncomputable def hybridListStepRule {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1)
    (x : Fin m → ℝ) : Fin m → Bool :=
  Classical.choose (listHybridPot_step hm hlam hA hη0 hη1 x)

lemma hybridListStepRule_spec {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1)
    (x : Fin m → ℝ) (b : Bool) :
    let W : ℝ := (totalWeight L : ℝ)
    let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
    listHybridPot L lam A (fun i => x i + signVal b *
        signVal (hybridListStepRule hm hlam hA hη0 hη1 x i)) ≤
      listHybridPot L lam A x +
        max 1 (W * Real.log (Real.cosh lam) / lam) +
        2 * W / (A * η) + K_lam * η := by
  have h := Classical.choose_spec (listHybridPot_step hm hlam hA hη0 hη1 x) b
  dsimp only [hybridListStepRule] at h ⊢
  linarith

/-- Running centered state computed recursively along a reversed transcript. -/
noncomputable def runHybridStateRev {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) :
    List Bool → (Fin m → ℝ)
  | [] => fun _ => 0
  | b :: rev_ys =>
    let prev := runHybridStateRev hm hlam hA hη0 hη1 rev_ys
    let s_b := hybridListStepRule hm hlam hA hη0 hη1 prev
    fun i => prev i + signVal b * signVal (s_b i)

/-- Deterministic causal feedback strategy driven by the hybrid potential `listHybridPot`. -/
noncomputable def hybridListStrategy {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) : FeedbackStrategy m :=
  fun ys =>
    hybridListStepRule hm hlam hA hη0 hη1
      (runHybridStateRev hm hlam hA hη0 hη1 ys.reverse)

lemma centeredState_hybridListStrategy_eq {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) (ys : List Bool) :
    centeredState (hybridListStrategy hm hlam hA hη0 hη1) ys =
      runHybridStateRev hm hlam hA hη0 hη1 ys.reverse := by
  induction ys using List.reverseRecOn with
  | nil =>
    ext i; simp [centeredState, runHybridStateRev]
  | append_singleton ys b ih =>
    ext i
    rw [centeredState_append_singleton, ih, List.reverse_append, List.reverse_singleton,
        List.singleton_append]
    rfl

/-- Telescoping bound on `listHybridPot` along any transcript `ys`. -/
lemma listHybridPot_hybridListStrategy_le {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) (ys : List Bool) :
    let W : ℝ := (totalWeight L : ℝ)
    let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
    listHybridPot L lam A (centeredState (hybridListStrategy hm hlam hA hη0 hη1) ys) ≤
      (W / lam) * Real.log (m : ℝ) +
      (ys.length : ℝ) * (max 1 (W * Real.log (Real.cosh lam) / lam) + 2 *
          W / (A * η) + K_lam * η) := by
  intro W K_lam
  induction ys using List.reverseRecOn with
  | nil =>
    have h0 : centeredState (hybridListStrategy hm hlam hA hη0 hη1) [] = fun _ => 0 := by
      ext i; simp [centeredState]
    rw [h0, List.length_nil, Nat.cast_zero, zero_mul, add_zero]
    exact listHybridPot_zero_le hm hlam hA
  | append_singleton ys b ih =>
    let strat := hybridListStrategy hm hlam hA hη0 hη1
    let prev := centeredState strat ys
    have hprev_eq : runHybridStateRev hm hlam hA hη0 hη1 ys.reverse = prev :=
      (centeredState_hybridListStrategy_eq hm hlam hA hη0 hη1 ys).symm
    have hnext_eq : centeredState strat (ys ++ [b]) =
        fun i => prev i + signVal b * signVal (strat ys i) := by
      ext i; exact centeredState_append_singleton strat ys b i
    have hinc := hybridListStepRule_spec hm hlam hA hη0 hη1 prev b
    dsimp only at hinc
    have hstrat_eq : strat ys = hybridListStepRule hm hlam hA hη0 hη1 prev := by
      change hybridListStepRule hm hlam hA hη0 hη1
          (runHybridStateRev hm hlam hA hη0 hη1 ys.reverse) = _
      rw [hprev_eq]
    rw [hstrat_eq] at hnext_eq
    rw [← hnext_eq] at hinc
    rw [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    linarith only [ih, hinc]

/-- **Equation (13) (Finite-blocklength guarantee for arbitrary `m ≥ L + 1` and `n ≥ 2`):**
Setting `A = n^(2/3)` and `η = n^(-1/3)` yields a deterministic causal strategy `strat` such that
on EVERY received transcript `ys` of length `n`:
`x_{[L+1]}(n) ≤ (ln m)/λ + n * max(1/W, ln(cosh λ)/λ) + (W/2 + 2 + K_λ/W) * n^(2/3)`. -/
theorem hybrid_list_finite_bound {L m n : ℕ} (hm : L + 1 ≤ m) (hn : 2 ≤ n)
    {lam : ℝ} (hlam : 0 < lam) :
    let W : ℝ := (totalWeight L : ℝ)
    let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
    ∃ strat : FeedbackStrategy m, ∀ ys : List Bool, ys.length = n →
      sortedDesc (centeredState strat ys) ⟨L, hm⟩ ≤
        Real.log (m : ℝ) / lam +
        (n : ℝ) * max (1 / W) (Real.log (Real.cosh lam) / lam) +
        (W / 2 + 2 + K_lam / W) * (n : ℝ) ^ ((2 : ℝ) / 3) := by
  intro W K_lam
  have hW_pos : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  have hW_ne : W ≠ 0 := ne_of_gt hW_pos
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let A : ℝ := (n : ℝ) ^ ((2 : ℝ) / 3)
  let η : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 3)
  have hA : 0 < A := Real.rpow_pos_of_pos hn_pos _
  have hη0 : 0 < η := Real.rpow_pos_of_pos hn_pos _
  have hη1 : η < 1 := by
    dsimp [η]
    have hgt1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact Real.rpow_lt_one_of_one_lt_of_neg hgt1 (by norm_num)
  refine ⟨hybridListStrategy hm hlam hA hη0 hη1, fun ys hlen => ?_⟩
  let strat := hybridListStrategy hm hlam hA hη0 hη1
  have hG_ub := listHybridPot_hybridListStrategy_le hm hlam hA hη0 hη1 ys
  have hG_lb := dyadicOrderPotH_le_listHybridPot hm hlam hA (centeredState strat ys)
  have hF_lb := totalWeight_mul_sortedDesc_le_dyadicOrderPotH hm (centeredState strat ys)
  rw [hlen] at hG_ub
  -- Combine `W * x_{[L]} ≤ G(x) + (A/2) W²`
  have hWx : W * sortedDesc (centeredState strat ys) ⟨L, hm⟩ ≤
      (W / lam) * Real.log (m : ℝ) +
      (n : ℝ) * (max 1 (W * Real.log (Real.cosh lam) / lam) + 2 * W / (A * η) + K_lam * η) +
      (A / 2) * W ^ 2 := by
    linarith only [hF_lb, hG_lb, hG_ub]
  -- Simplify `A * η = n^(1/3)`, `n / (A * η) = n^(2/3)`, `n * η = n^(2/3)`
  have hAη : A * η = (n : ℝ) ^ ((1 : ℝ) / 3) := by
    dsimp [A, η]; rw [← Real.rpow_add hn_pos]; congr 1; norm_num
  have hn_div : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hn_pos _)), ← Real.rpow_add hn_pos]
    norm_num
  have hn_mul : (n : ℝ) * η = (n : ℝ) ^ ((2 : ℝ) / 3) := by
    dsimp [η]
    calc (n : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3)
        = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 : ℝ) / 3) := by rw [Real.rpow_one]
      _ = (n : ℝ) ^ ((1 : ℝ) + -(1 : ℝ) / 3) := (Real.rpow_add hn_pos _ _).symm
      _ = (n : ℝ) ^ ((2 : ℝ) / 3) := by norm_num
  have ht1 : (n : ℝ) * (2 * W / (A * η)) = 2 * W * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hAη, mul_div_assoc']
    calc (n : ℝ) * (2 * W) / (n : ℝ) ^ ((1 : ℝ) / 3)
        = 2 * W * ((n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
      _ = 2 * W * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hn_div]
  have ht2 : (n : ℝ) * (K_lam * η) = K_lam * (n : ℝ) ^ ((2 : ℝ) / 3) := by
    calc (n : ℝ) * (K_lam * η) = K_lam * ((n : ℝ) * η) := by ring
      _ = K_lam * (n : ℝ) ^ ((2 : ℝ) / 3) := by rw [hn_mul]
  have hmax_W : max 1 (W * Real.log (Real.cosh lam) / lam) =
      W * max (1 / W) (Real.log (Real.cosh lam) / lam) := by
    rw [mul_max_of_nonneg _ _ (le_of_lt hW_pos)]
    congr 1
    · field_simp [hW_ne]
    · ring
  have hrhs_eq :
      (W / lam) * Real.log (m : ℝ) +
      (n : ℝ) * (max 1 (W * Real.log (Real.cosh lam) / lam) + 2 * W / (A * η) + K_lam * η) +
      (A / 2) * W ^ 2 =
      W * (Real.log (m : ℝ) / lam +
        (n : ℝ) * max (1 / W) (Real.log (Real.cosh lam) / lam) +
        (W / 2 + 2 + K_lam / W) * (n : ℝ) ^ ((2 : ℝ) / 3)) := by
    rw [mul_add, mul_add, ht1, ht2, hmax_W]
    dsimp [A]
    field_simp [hW_ne]
    ring
  rw [hrhs_eq] at hWx
  exact le_of_mul_le_mul_left hWx hW_pos

/-- Strict upper bound `x_{[L]}(ys) < (1 - 2e) n` implies at most `L` messages have
`mismatchCount ≤ ⌊e n⌋`, hence `AdmissibleListCode L n e m`. -/
lemma admissibleListCode_of_sortedDesc_lt {L m n : ℕ} (hm : L + 1 ≤ m) {e : ℝ}
    (strat : FeedbackStrategy m)
    (hbound : ∀ ys : List Bool, ys.length = n →
      sortedDesc (centeredState strat ys) ⟨L, hm⟩ < (1 - 2 * e) * (n : ℝ)) :
    AdmissibleListCode L n e m := by
  refine ⟨strat, fun ys hlen => ?_⟩
  have hlt := hbound ys hlen
  let S := Finset.univ.filter fun i : Fin m => (mismatchCount strat ys i : ℤ) ≤ ⌊e * (n : ℝ)⌋
  let σ := descPerm (centeredState strat ys)
  have hsub_rank : ∀ i ∈ S, (σ.symm i).val < L := by
    intro i hi
    have hleZ : (mismatchCount strat ys i : ℤ) ≤ ⌊e * (n : ℝ)⌋ := (Finset.mem_filter.mp hi).2
    have hleR : (mismatchCount strat ys i : ℝ) ≤ e * (n : ℝ) :=
      le_trans (by exact_mod_cast hleZ) (Int.floor_le (e * (n : ℝ)))
    have hstate_ge : (1 - 2 * e) * (n : ℝ) ≤ centeredState strat ys i := by
      unfold centeredState; rw [hlen]; linarith
    by_contra hge; push Not at hge
    have hanti :=
        sortedDesc_antitone (centeredState strat ys) (show (⟨L, hm⟩ : Fin m) ≤ σ.symm i from hge)
    have hval : sortedDesc (centeredState strat ys) (σ.symm i) = centeredState strat ys i := by
      simp [sortedDesc, σ]
    rw [hval] at hanti
    linarith
  by_cases hL0 : L = 0
  · subst hL0
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by
      have := hsub_rank i hi; omega
    change S.card ≤ 0
    rw [hS]; simp
  · let f : Fin m → Fin L := fun i =>
      if h : (σ.symm i).val < L then ⟨(σ.symm i).val, h⟩ else ⟨0, by omega⟩
    have hf_inj : Set.InjOn f (S : Set (Fin m)) := by
      intro i1 hi1 i2 hi2 heq
      have h1 := hsub_rank i1 hi1
      have h2 := hsub_rank i2 hi2
      have hval : (σ.symm i1).val = (σ.symm i2).val := by
        have := congrArg Fin.val heq
        simpa [f, h1, h2] using this
      exact σ.symm.injective (Fin.ext hval)
    calc S.card = (S.image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Finset.univ : Finset (Fin L)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = L := by simp

/-! ### 2. Asymptotic Achievability & Exact Capacity Theorem (Eqs. (1)–(2)) -/

/-- **Full Asymptotic Achievability (Section 5 of G4L-CAPACITY):**
For every `L ≥ 1`, `0 < e < ρ_L`, and `ε > 0`, eventually for all large `n`,
`optListCapacity L e - ε ≤ log2 (maxListCodeSize L n e : ℝ) / n`. -/
theorem list_capacity_achievability {L : ℕ} (hL : 1 ≤ L) {e ε : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      optListCapacity L e - ε ≤ log2 (maxListCodeSize L n e : ℝ) / (n : ℝ) := by
  -- If `optListCapacity L e - ε ≤ 0`, trivial since `maxListCodeSize L n e ≥ L ≥ 1`
  by_cases hnonpos : optListCapacity L e - ε ≤ 0
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
    have hm_ge1 : (1 : ℝ) ≤ maxListCodeSize L n e := by
      have : L ≤ maxListCodeSize L n e :=
        le_maxListCodeSize (le_of_lt he0) (admissibleListCode_of_le L n e le_rfl)
      exact_mod_cast (show 1 ≤ maxListCodeSize L n e by omega)
    have hlog_nn : 0 ≤ log2 (maxListCodeSize L n e : ℝ) / (n : ℝ) :=
      div_nonneg (div_nonneg (Real.log_nonneg hm_ge1) (le_of_lt log2_pos_denom)) (le_of_lt hn_pos)
    linarith
  push Not at hnonpos
  -- Obtain optimal `lam > 0` attaining `optListCapacity L e` via Section 6 duality
  obtain ⟨lamStar, hlamStar0, hlamStarEq, _, _⟩ := exists_unique_lamStar hL
  obtain ⟨_, ⟨lam, hlam, hdual_eq⟩, _⟩ :=
      optListCapacity_eq_piecewise hL he0 heρ hlamStar0 hlamStarEq
  let W : ℝ := (totalWeight L : ℝ)
  have hW_pos : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
  let R : ℝ := optListCapacity L e - ε / 2
  have hR_pos : 0 < R := by dsimp [R]; linarith
  let C_rem : ℝ := W / 2 + 2 + K_lam / W
  have hC_nn : 0 ≤ C_rem := by
    have hsh_nn : 0 ≤ Real.sinh lam := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -lam ≤ lam by linarith)]
    have hK_nn : 0 ≤ K_lam :=
        div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hsh_nn) (le_of_lt hlam)
    dsimp [C_rem]; positivity
  -- Linear margin from `R < optListCapacity L e`:
  let margin : ℝ := (ε / 2) * Real.log 2 / lam
  have hmargin_pos : 0 < margin := by dsimp [margin]; positivity
  -- Eventual conditions on `n`:
  -- (1) `C_rem * n^(-1/3) < margin`
  have htend_rem : Filter.Tendsto (fun n : ℕ => C_rem / (n : ℝ) ^ ((1 : ℝ) /
      3)) Filter.atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨max 1 (Nat.ceil ((max b 0) ^ 3)), fun n hn => ?_⟩
    have hle : (max b 0) ^ 3 ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) hn))
    have hnn : 0 ≤ max b 0 := le_max_right b 0
    have hrpow : ((max b 0) ^ 3) ^ ((1 : ℝ) / 3) = max b 0 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]; norm_num
    calc b ≤ max b 0 := le_max_left b 0
      _ = ((max b 0) ^ 3) ^ ((1 : ℝ) / 3) := hrpow.symm
      _ ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (pow_nonneg hnn 3) hle (by norm_num)
  have hev_rem : ∀ᶠ n : ℕ in Filter.atTop, C_rem / (n : ℝ) ^ ((1 : ℝ) / 3) < margin :=
    htend_rem.eventually (gt_mem_nhds hmargin_pos)
  -- (2) `2^(n R) ≥ L + 2` so `m_n = ⌊2^(n R)⌋ ≥ L + 1` and `m_n ≥ (1/2) * 2^(n R)`
  have htend_pow : Filter.Tendsto (fun n : ℕ => (2 : ℝ) ^ ((n : ℝ) *
      R)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨Nat.ceil ((max (Real.log (max b 1)) 0 + 1) / (R * Real.log 2)), fun n hn => ?_⟩
    have hle : (max (Real.log (max b 1)) 0 + 1) / (R * Real.log 2) ≤ (n : ℝ) :=
      le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
    have hmul : max (Real.log (max b 1)) 0 + 1 ≤ (n : ℝ) * (R * Real.log 2) := by
      rwa [div_le_iff₀ (mul_pos hR_pos log2_pos_denom)] at hle
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 : Real.log (max b 1) ≤ Real.log 2 * ((n : ℝ) * R) := by
      linarith [le_max_left (Real.log (max b 1)) 0]
    have h2 : max b 1 ≤ Real.exp (Real.log 2 * ((n : ℝ) * R)) := by
      rw [← Real.exp_log (lt_of_lt_of_le (by norm_num) (le_max_right b 1))]
      exact Real.exp_le_exp.2 h1
    exact le_trans (le_max_left b 1) h2
  have hev_big : ∀ᶠ n : ℕ in Filter.atTop, ((L + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    htend_pow.eventually (Filter.eventually_ge_atTop _)
  -- (3) `1 / n ≤ ε / 2`
  have hev_1n : ∀ᶠ n : ℕ in Filter.atTop, (1 : ℝ) / (n : ℝ) ≤ ε / 2 :=
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop).eventually
      (Iic_mem_nhds (half_pos hε))
  filter_upwards [Filter.eventually_ge_atTop 2, hev_rem, hev_big, hev_1n] with n hn2 hrem hbig h1n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  let m : ℕ := Nat.floor ((2 : ℝ) ^ ((n : ℝ) * R))
  have hm_ge : L + 1 ≤ m := by
    have h1 : ((L + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := hbig
    have h2 : L + 2 ≤ m := Nat.le_floor h1
    omega
  have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) :=
    Nat.floor_le (le_of_lt (Real.rpow_pos_of_pos (by norm_num) _))
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hm_ge_half : (2 : ℝ) ^ ((n : ℝ) * R - 1) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((2 : ℝ) ^ ((n : ℝ) * R))
    have hge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * R) := by
      have : (2 : ℝ) ≤ ((L + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ L + 2 by omega)
      linarith
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    linarith
  -- Apply Equation (13) (`hybrid_list_finite_bound`)
  obtain ⟨strat, hstrat⟩ := hybrid_list_finite_bound (L := L) hm_ge hn2 hlam
  have hadm : AdmissibleListCode L n e m := by
    refine admissibleListCode_of_sortedDesc_lt hm_ge strat fun ys hlen => ?_
    have hfin := hstrat ys hlen
    have hlogm : Real.log (m : ℝ) / lam ≤ (n : ℝ) * (R * Real.log 2 / lam) := by
      have h1 := Real.log_le_log hm_pos hm_le_pow
      rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h1
      have h2 := div_le_div_of_nonneg_right h1 (le_of_lt hlam)
      have hrew : (n : ℝ) * R * Real.log 2 / lam = (n : ℝ) * (R * Real.log 2 / lam) := by ring
      linarith
    have hmax_eq : max (1 / W) (Real.log (Real.cosh lam) / lam) =
        max (lam / W) (Real.log (Real.cosh lam)) / lam := by
      have h1 : 1 / W = (lam / W) / lam := by field_simp [ne_of_gt hlam, ne_of_gt hW_pos]
      rw [h1]
      rcases le_total (lam / W) (Real.log (Real.cosh lam)) with hle | hle
      · rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hle (le_of_lt hlam))]
      · rw [max_eq_left hle, max_eq_left (div_le_div_of_nonneg_right hle (le_of_lt hlam))]
    have hsum_coef : R * Real.log 2 / lam + max (1 / W) (Real.log (Real.cosh lam) / lam) =
        (1 - 2 * e) - margin := by
      rw [hmax_eq]
      have hopt_mul : optListCapacity L e * Real.log 2 =
          (1 - 2 * e) * lam - max (lam / W) (Real.log (Real.cosh lam)) := by
        rw [← hdual_eq]; dsimp [W]; field_simp [ne_of_gt log2_pos_denom]
      dsimp [R, margin]
      have hne : lam ≠ 0 := ne_of_gt hlam
      field_simp [hne]
      linarith [hopt_mul]
    have hrem_n : C_rem * (n : ℝ) ^ ((2 : ℝ) / 3) < (n : ℝ) * margin := by
      have hmul := mul_lt_mul_of_pos_left hrem hn_pos
      have hl : (n : ℝ) * (C_rem / (n : ℝ) ^ ((1 : ℝ) / 3)) = C_rem * (n : ℝ) ^ ((2 : ℝ) / 3) := by
        have hn_div : (n : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) ^ ((2 : ℝ) / 3) := by
          rw [div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hn_pos _)), ← Real.rpow_add hn_pos]
          norm_num
        rw [← mul_div_assoc, mul_comm (n : ℝ) C_rem, mul_div_assoc, hn_div]
      linarith
    have hlin : (n : ℝ) * (R * Real.log 2 / lam) + (n : ℝ) * max (1 /
        W) (Real.log (Real.cosh lam) / lam) +
        C_rem * (n : ℝ) ^ ((2 : ℝ) / 3) < (1 - 2 * e) * (n : ℝ) := by
      have : (n : ℝ) * (R * Real.log 2 / lam) + (n : ℝ) * max (1 /
          W) (Real.log (Real.cosh lam) / lam) =
          (n : ℝ) * ((1 - 2 * e) - margin) := by
        rw [← mul_add, hsum_coef]
      linarith
    dsimp [C_rem, W, K_lam] at hlin
    linarith
  have hm_le_M : (m : ℝ) ≤ (maxListCodeSize L n e : ℝ) :=
    Nat.cast_le.mpr (le_maxListCodeSize (le_of_lt he0) hadm)
  have hlog_M : (n : ℝ) * R - 1 ≤ log2 (maxListCodeSize L n e : ℝ) := by
    have h1 := log2_le_log2 (Real.rpow_pos_of_pos (by norm_num) _) (le_trans hm_ge_half hm_le_M)
    rwa [log2_two_rpow] at h1
  have hdiv := div_le_div_of_nonneg_right hlog_M (le_of_lt hn_pos)
  rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hn_pos)] at hdiv
  dsimp [R] at hdiv
  linarith

/-- **Main Theorem (Exact Adversarial List-Decoding Capacity, Eq. (1) of G4L-CAPACITY).**
For every fixed list size `L ≥ 1` and every error fraction `0 < e < ρ_L`:
`lim_{n → ∞} log2 (maxListCodeSize L n e) / n = optListCapacity L e = dualListCapacity L e`. -/
theorem exact_list_decoding_capacity {L : ℕ} (hL : 1 ≤ L) {e : ℝ}
    (he0 : 0 < e) (heρ : e < optRadius L) :
    Filter.Tendsto
      (fun n : ℕ => log2 (maxListCodeSize L n e : ℝ) / (n : ℝ))
      Filter.atTop (nhds (optListCapacity L e)) ∧
    optListCapacity L e = dualListCapacity L e := by
  obtain ⟨lamStar, hlamStar0, hlamStarEq, _, _⟩ := exists_unique_lamStar hL
  obtain ⟨_, _, hdual⟩ := optListCapacity_eq_piecewise hL he0 heρ hlamStar0 hlamStarEq
  refine ⟨?_, hdual.symm⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hboth := (list_capacity_converse hL he0 heρ (half_pos hε)).and
    (list_capacity_achievability hL he0 heρ (half_pos hε))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hboth
  refine ⟨N, fun n hn => ?_⟩
  rcases hN n hn with ⟨h1, h2⟩
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Piecewise Capacity Characterization (Eq. (2) of G4L-CAPACITY):**
For every `L ≥ 1`, there exists `λ_* > 0` with `ln(cosh λ_*) = λ_* / (2^(L+1) - 1)` and
`t_* = (1 + exp(2 λ_*))⁻¹ ∈ (0, ρ_L)` such that for all `0 < e < ρ_L`,
`lim_{n → ∞} log2 (M_L(n, e)) / n = if e ≤ t_* then 1 - h₂(e) else (2 λ_* / ln 2) (ρ_L - e)`.
On the linear branch the slope with respect to the error fraction is $-2\lambda_*/\ln 2$.
The coefficient of the distance $\rho_L-e$ is positive. -/
theorem exact_list_decoding_capacity_piecewise {L : ℕ} (hL : 1 ≤ L) :
    ∃ lamStar : ℝ, 0 < lamStar ∧
      Real.log (Real.cosh lamStar) = lamStar / (totalWeight L : ℝ) ∧
      0 < (1 + Real.exp (2 * lamStar))⁻¹ ∧
      (1 + Real.exp (2 * lamStar))⁻¹ < optRadius L ∧
      ∀ e : ℝ, 0 < e → e < optRadius L →
        Filter.Tendsto
          (fun n : ℕ => log2 (maxListCodeSize L n e : ℝ) / (n : ℝ))
          Filter.atTop
          (nhds (if e ≤ (1 + Real.exp (2 * lamStar))⁻¹ then 1 - binEntropy e
                 else (2 * lamStar / Real.log 2) * (optRadius L - e))) := by
  obtain ⟨lamStar, hlam0, hlamEq, ht0, htρ⟩ := exists_unique_lamStar hL
  refine ⟨lamStar, hlam0, hlamEq, ht0, htρ, fun e he0 heρ => ?_⟩
  obtain ⟨hpiece, _, _⟩ := optListCapacity_eq_piecewise hL he0 heρ hlam0 hlamEq
  rw [← hpiece]
  exact (exact_list_decoding_capacity hL he0 heρ).1

end FeedbackListDecoding
