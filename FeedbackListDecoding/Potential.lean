module

public import FeedbackListDecoding.GreedyBalance
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.Order.Rearrangement
public import Mathlib.Algebra.BigOperators.Field

/-!
# Non-Convex Dyadic Order-Statistic Potential and Exact Peeling Minimizer

This file formalizes the core potential method:
* The non-convex dyadically weighted order-statistic potential
  `F(y) = ∑_{j=0}^L 2^j y_{[j]}` on `ℝ^m`.
* Its log-sum-exp infimal convolution
  `G_β(x) = ⨅ y, (F(y) + W β log ((1/m) ∑_i exp((x_i - y_i)/β)))`.
* The explicit dyadic peeling algorithm producing weights `p_i > 0` with
  `∑ p_i = W = 2^(L+1) - 1`, `p_i = 2^i` for `i < d ≤ L`, and `p_i ≤ 2^d` for `i ≥ d`.
* The algebraic KKT global optimality certificate proving `y*_i = x_i - β log p_i`
  attains the exact global infimum `G_β(x)`.
* The exact one-step potential inequality
  `G_β(x + b s) - G_β(x) ≤ W β log (cosh(1/β) + (b δ / W) sinh(1/β))` with `|δ| ≤ 1`,
  and its quadratic relaxation `≤ b δ + W / (2 β)`.
-/

@[expose] public section

namespace FeedbackListDecoding

lemma sinh_nonneg_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  rw [Real.sinh_eq]
  have h : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
  linarith

/-! ### 1. Descending Order Statistics -/

/-- Permutation sorting `x : Fin m → ℝ` into non-increasing order. -/
noncomputable def descPerm {m : ℕ} (x : Fin m → ℝ) : Equiv.Perm (Fin m) :=
  Tuple.sort (fun i => -x i)

/-- Descending order statistics of `x : Fin m → ℝ`. -/
noncomputable def sortedDesc {m : ℕ} (x : Fin m → ℝ) : Fin m → ℝ :=
  x ∘ descPerm x

lemma sortedDesc_antitone {m : ℕ} (x : Fin m → ℝ) : Antitone (sortedDesc x) := by
  intro i j hij
  have h := Tuple.monotone_sort (fun k => -x k) hij
  change -x (descPerm x i) ≤ -x (descPerm x j) at h
  change x (descPerm x j) ≤ x (descPerm x i)
  linarith

/-- Pigeonhole comparison for antitone vectors related by a pointwise-dominated permutation. -/
lemma antitone_le_of_perm_le {m : ℕ} {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) (π : Equiv.Perm (Fin m))
    (hle : ∀ j, a j ≤ b (π j)) :
    ∀ k : Fin m, a k ≤ b k := by
  intro k
  let A : Finset (Fin m) := Finset.univ.filter fun j => j.val ≤ k.val
  let B : Finset (Fin m) := Finset.univ.filter fun i => k.val ≤ i.val
  have hAcard : A.card = k.val + 1 := by
    have hbij : A.card = (Finset.range (k.val + 1)).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_filter] at hj
        rw [Finset.mem_range]; omega
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro n hn
        rw [Finset.mem_range] at hn
        refine ⟨⟨n, by omega⟩, ?_, rfl⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, show n ≤ k.val by omega⟩
    rw [hbij, Finset.card_range]
  have hBcard : B.card = m - k.val := by
    have hbij : B.card = (Finset.Ico k.val m).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_Ico]; exact ⟨hi.2, i.isLt⟩
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro n hn
        rw [Finset.mem_Ico] at hn
        refine ⟨⟨n, hn.2⟩, ?_, rfl⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hn.1⟩
    rw [hbij, Nat.card_Ico]
  have himg_card : (A.image π).card = k.val + 1 := by
    rw [Finset.card_image_of_injective _ π.injective, hAcard]
  have hinter : ((A.image π) ∩ B).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (A.image π) B := Finset.disjoint_iff_inter_eq_empty.2 hemp
    have hunion := Finset.card_union_of_disjoint hdisj
    have hle_univ : (A.image π ∪ B).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_univ _
    rw [hunion, himg_card, hBcard, Finset.card_univ, Fintype.card_fin] at hle_univ
    omega
  rcases hinter with ⟨i, hi⟩
  rw [Finset.mem_inter, Finset.mem_image, Finset.mem_filter] at hi
  rcases hi with ⟨⟨j, hjA, hπj⟩, _, hk_le_i⟩
  rw [Finset.mem_filter] at hjA
  have h1 : a k ≤ a j := ha hjA.2
  have h2 : a j ≤ b (π j) := hle j
  have h3 : b i ≤ b k := hb hk_le_i
  rw [hπj] at h2
  linarith

lemma antitone_eq_of_perm {m : ℕ} {a b : Fin m → ℝ}
    (ha : Antitone a) (hb : Antitone b) (π : Equiv.Perm (Fin m))
    (heq : ∀ j, a j = b (π j)) :
    a = b := by
  funext k
  apply le_antisymm
  · exact antitone_le_of_perm_le ha hb π (fun j => le_of_eq (heq j)) k
  · refine antitone_le_of_perm_le hb ha π.symm (fun i => ?_) k
    have := heq (π.symm i)
    simp only [Equiv.apply_symm_apply] at this
    exact le_of_eq this.symm

lemma sortedDesc_comp_perm {m : ℕ} (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    sortedDesc (x ∘ τ) = sortedDesc x := by
  refine antitone_eq_of_perm (sortedDesc_antitone (x ∘ τ)) (sortedDesc_antitone x)
    ((descPerm (x ∘ τ)).trans (τ.trans (descPerm x).symm)) (fun j => ?_)
  simp [sortedDesc]

lemma sortedDesc_of_antitone {m : ℕ} {x : Fin m → ℝ} (hx : Antitone x) :
    sortedDesc x = x := by
  refine antitone_eq_of_perm (sortedDesc_antitone x) hx (descPerm x) (fun j => rfl)

lemma sortedDesc_mono {m : ℕ} {x y : Fin m → ℝ} (hxy : ∀ i, x i ≤ y i) :
    ∀ k : Fin m, sortedDesc x k ≤ sortedDesc y k := by
  refine antitone_le_of_perm_le (sortedDesc_antitone x) (sortedDesc_antitone y)
    ((descPerm x).trans (descPerm y).symm) (fun j => ?_)
  simp only [sortedDesc, Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact hxy (descPerm x j)

lemma sortedDesc_add_const {m : ℕ} (x : Fin m → ℝ) (c : ℝ) :
    sortedDesc (fun i => x i + c) = fun j => sortedDesc x j + c := by
  have hant : Antitone (fun j => sortedDesc x j + c) := by
    intro i j hij
    have := sortedDesc_antitone x hij
    linarith
  refine antitone_eq_of_perm (sortedDesc_antitone _) hant
    ((descPerm (fun i => x i + c)).trans (descPerm x).symm) (fun j => ?_)
  simp [sortedDesc]

lemma sortedDesc_zero {m : ℕ} : sortedDesc (fun _ : Fin m => (0 : ℝ)) = fun _ => 0 :=
  sortedDesc_of_antitone fun _ _ _ => le_rfl

/-- Connection between the `(L+1)`-th largest coordinate `sortedDesc x ⟨L, _⟩`
and the count of coordinates exceeding a threshold. -/
lemma card_filter_gt_le_of_sortedDesc_le {m : ℕ} (x : Fin m → ℝ) (L : ℕ) (hm : L + 1 ≤ m)
    {M : ℝ} (hM : sortedDesc x ⟨L, by omega⟩ ≤ M) :
    (Finset.univ.filter fun i : Fin m => M < x i).card ≤ L := by
  set σ := descPerm x
  let S : Finset (Fin m) := Finset.univ.filter fun j => j.val < L
  have hScard : S.card = L := by
    have hbij : S.card = (Finset.range L).card := by
      refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_range]; exact hj.2
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro n hn
        rw [Finset.mem_range] at hn
        refine ⟨⟨n, by omega⟩, ?_, rfl⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hn⟩
    rw [hbij, Finset.card_range]
  have hsub : (Finset.univ.filter fun i : Fin m => M < x i) ⊆ S.image σ := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_image]
    refine ⟨σ.symm i, ?_, Equiv.apply_symm_apply σ i⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    by_contra hge
    push Not at hge
    have hle : sortedDesc x (σ.symm i) ≤ sortedDesc x ⟨L, by omega⟩ :=
      sortedDesc_antitone x hge
    have heq : sortedDesc x (σ.symm i) = x i := by simp [sortedDesc, σ]
    linarith [hi.2]
  calc
    (Finset.univ.filter fun i : Fin m => M < x i).card
      ≤ (S.image σ).card := Finset.card_le_card hsub
    _ = S.card := Finset.card_image_of_injective S σ.injective
    _ = L := hScard

/-! ### 2. Non-Convex Dyadic Order-Statistic Potential & Log-Sum-Exp Smoothing -/

/-- Dyadic weight `w_j = 2^j` for `j ≤ L` and `0` for `j > L`. -/
def orderWeight (L : ℕ) (j : ℕ) : ℝ :=
  if j ≤ L then (2 : ℝ) ^ j else 0

lemma orderWeight_nonneg (L j : ℕ) : 0 ≤ orderWeight L j := by
  unfold orderWeight; split_ifs <;> positivity

lemma sum_orderWeight {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) :
    ∑ j : Fin m, orderWeight L j.val = (totalWeight L : ℝ) := by
  rw [totalWeight_cast]
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, (2 : ℝ) ^ j = (2 : ℝ) ^ k - 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      ring
  have hsum : ∑ j : Fin m, orderWeight L j.val =
      ∑ j ∈ Finset.range (L + 1), (2 : ℝ) ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => orderWeight L j) m]
    have hsub : Finset.range (L + 1) ⊆ Finset.range m := Finset.range_mono hm
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      simp [orderWeight, Nat.le_of_lt_succ hj]
    · intro j _ hnot
      rw [Finset.mem_range] at hnot
      have hgt : ¬ j ≤ L := by omega
      simp [orderWeight, hgt]
  rw [hsum, hgeom (L + 1)]

/-- Non-convex dyadic order-statistic potential `F(y) = ∑_{j=0}^L 2^j y_{[j]}`. -/
noncomputable def dyadicOrderPot {m : ℕ} (L : ℕ) (y : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, orderWeight L j.val * sortedDesc y j

lemma dyadicOrderPot_comp_perm {m : ℕ} (L : ℕ) (y : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    dyadicOrderPot L (y ∘ τ) = dyadicOrderPot L y := by
  unfold dyadicOrderPot
  rw [sortedDesc_comp_perm]

lemma dyadicOrderPot_of_antitone {m : ℕ} (L : ℕ) {y : Fin m → ℝ} (hy : Antitone y) :
    dyadicOrderPot L y = ∑ j : Fin m, orderWeight L j.val * y j := by
  unfold dyadicOrderPot
  rw [sortedDesc_of_antitone hy]

lemma dyadicOrderPot_mono {m : ℕ} (L : ℕ) {x y : Fin m → ℝ} (hxy : ∀ i, x i ≤ y i) :
    dyadicOrderPot L x ≤ dyadicOrderPot L y := by
  unfold dyadicOrderPot
  refine Finset.sum_le_sum fun j _ => ?_
  exact mul_le_mul_of_nonneg_left (sortedDesc_mono hxy j) (orderWeight_nonneg L j.val)

lemma dyadicOrderPot_add_const {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (y : Fin m → ℝ) (c : ℝ) :
    dyadicOrderPot L (fun i => y i + c) = dyadicOrderPot L y + (totalWeight L : ℝ) * c := by
  unfold dyadicOrderPot
  rw [sortedDesc_add_const]
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_orderWeight L hm]

lemma dyadicOrderPot_zero {m : ℕ} (L : ℕ) :
    dyadicOrderPot L (fun _ : Fin m => (0 : ℝ)) = 0 := by
  unfold dyadicOrderPot
  simp [sortedDesc_zero]

lemma totalWeight_mul_kth_le_dyadicOrderPot {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (y : Fin m → ℝ) :
    (totalWeight L : ℝ) * sortedDesc y ⟨L, by omega⟩ ≤ dyadicOrderPot L y := by
  rw [← sum_orderWeight L hm, Finset.sum_mul]
  unfold dyadicOrderPot
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j.val ≤ L
  · exact mul_le_mul_of_nonneg_left (sortedDesc_antitone y hj) (orderWeight_nonneg L j.val)
  · simp [orderWeight, hj]

/-- Log-sum-exp smoothing penalty `φ_β(u) = W β log((1/m) ∑_i exp(u_i / β))`. -/
noncomputable def lseSmooth {m : ℕ} (L : ℕ) (β : ℝ) (u : Fin m → ℝ) : ℝ :=
  (totalWeight L : ℝ) * β * Real.log ((∑ i : Fin m, Real.exp (u i / β)) / (m : ℝ))

lemma lseSmooth_comp_perm {m : ℕ} (L : ℕ) (β : ℝ) (u : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    lseSmooth L β (u ∘ τ) = lseSmooth L β u := by
  unfold lseSmooth
  congr 3
  exact Equiv.sum_comp τ (fun i => Real.exp (u i / β))

lemma lseSmooth_zero {m : ℕ} (hm : 0 < m) (L : ℕ) (β : ℝ) :
    lseSmooth L β (fun _ : Fin m => (0 : ℝ)) = 0 := by
  unfold lseSmooth
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  simp [div_self hmR]

lemma lseSmooth_sub_const {m : ℕ} (hm : 0 < m) (L : ℕ) {β : ℝ} (hβ : 0 < β)
    (u : Fin m → ℝ) (c : ℝ) :
    lseSmooth L β (fun i => u i - c) = lseSmooth L β u - (totalWeight L : ℝ) * c := by
  unfold lseSmooth
  have hsum_pos : 0 < ∑ i : Fin m, Real.exp (u i / β) := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact Finset.sum_pos (fun i _ => Real.exp_pos _) hne
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hrew : (∑ i : Fin m, Real.exp ((u i - c) / β)) / (m : ℝ) =
      Real.exp (-c / β) * ((∑ i : Fin m, Real.exp (u i / β)) / (m : ℝ)) := by
    have hterm : ∀ i : Fin m, Real.exp ((u i - c) / β) =
        Real.exp (-c / β) * Real.exp (u i / β) := by
      intro i
      rw [← Real.exp_add]
      congr 1; ring
    simp_rw [hterm, ← Finset.mul_sum]
    ring
  rw [hrew, Real.log_mul (Real.exp_pos _).ne' (div_pos hsum_pos hm_pos).ne', Real.log_exp]
  have hβne : β ≠ 0 := hβ.ne'
  field_simp [hβne]
  ring

/-- Infimal-convolution objective `Φ(x, y) = F(y) + φ_β(x - y)`. -/
noncomputable def infConvObj {m : ℕ} (L : ℕ) (β : ℝ) (x y : Fin m → ℝ) : ℝ :=
  dyadicOrderPot L y + lseSmooth L β (fun i => x i - y i)

lemma infConvObj_shift {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x y : Fin m → ℝ) (c : ℝ) :
    infConvObj L β x (fun i => y i + c) = infConvObj L β x y := by
  unfold infConvObj
  rw [dyadicOrderPot_add_const L hm y c]
  have hsub : (fun i => x i - (y i + c)) = (fun i => (x i - y i) - c) := by
    funext i; ring
  rw [hsub, lseSmooth_sub_const (by omega) L hβ (fun i => x i - y i) c]
  ring

lemma infConvObj_ge_self_sub {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x y : Fin m → ℝ) :
    dyadicOrderPot L x - (totalWeight L : ℝ) * β * Real.log (m : ℝ) ≤ infConvObj L β x y := by
  have hm0 : 0 < m := by omega
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  let c : ℝ := Finset.univ.sup' hne (fun i => x i - y i)
  rcases Finset.exists_mem_eq_sup' hne (fun i => x i - y i) with ⟨i₀, _, hc_eq⟩
  rw [← infConvObj_shift L hm hβ x y c]
  unfold infConvObj
  have hmono : dyadicOrderPot L x ≤ dyadicOrderPot L (fun i => y i + c) := by
    refine dyadicOrderPot_mono L fun i => ?_
    have hi : x i - y i ≤ c := Finset.le_sup' (fun j => x j - y j) (Finset.mem_univ i)
    linarith
  have hsum_ge_one : (1 : ℝ) ≤ ∑ i : Fin m, Real.exp ((x i - (y i + c)) / β) := by
    have hi₀ : Real.exp ((x i₀ - (y i₀ + c)) / β) = 1 := by
      have : x i₀ - (y i₀ + c) = 0 := by linarith
      simp [this]
    rw [← hi₀]
    exact Finset.single_le_sum (fun i _ => (Real.exp_pos ((x i - (y i +
        c)) / β)).le) (Finset.mem_univ i₀)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hlse : -(totalWeight L : ℝ) * β * Real.log (m : ℝ) ≤
      lseSmooth L β (fun i => x i - (y i + c)) := by
    unfold lseSmooth
    have hlog : -Real.log (m : ℝ) ≤
        Real.log ((∑ i : Fin m, Real.exp ((x i - (y i + c)) / β)) / (m : ℝ)) := by
      rw [← Real.log_inv, inv_eq_one_div]
      exact Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hsum_ge_one hm_pos.le)
    have hWβ : 0 ≤ (totalWeight L : ℝ) * β := by
      have : (0 : ℝ) ≤ (totalWeight L : ℝ) := Nat.cast_nonneg _
      positivity
    nlinarith
  linarith

/-- The log-smoothed non-convex infimal convolution potential `G_β(x)`. -/
noncomputable def smoothPot {m : ℕ} (L : ℕ) (β : ℝ) (x : Fin m → ℝ) : ℝ :=
  ⨅ y : Fin m → ℝ, infConvObj L β x y

lemma infConvObj_bddBelow {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) :
    BddBelow (Set.range (infConvObj L β x)) :=
  ⟨dyadicOrderPot L x - (totalWeight L : ℝ) * β * Real.log (m : ℝ), by
    rintro _ ⟨y, rfl⟩
    exact infConvObj_ge_self_sub L hm hβ x y⟩

lemma smoothPot_le_obj {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x y : Fin m → ℝ) :
    smoothPot L β x ≤ infConvObj L β x y :=
  ciInf_le (infConvObj_bddBelow L hm hβ x) y

lemma smoothPot_le_self {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β) (x : Fin m → ℝ) :
    smoothPot L β x ≤ dyadicOrderPot L x := by
  calc
    smoothPot L β x ≤ infConvObj L β x x := smoothPot_le_obj L hm hβ x x
    _ = dyadicOrderPot L x := by
      unfold infConvObj
      have h0 : (fun i => x i - x i) = fun _ => 0 := by funext i; ring
      rw [h0, lseSmooth_zero (by omega) L β, add_zero]

lemma smoothPot_ge_self_sub {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) :
    dyadicOrderPot L x - (totalWeight L : ℝ) * β * Real.log (m : ℝ) ≤ smoothPot L β x :=
  le_ciInf fun y => infConvObj_ge_self_sub L hm hβ x y

lemma smoothPot_zero_le_zero {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β) :
    smoothPot L β (fun _ : Fin m => (0 : ℝ)) ≤ 0 := by
  simpa [dyadicOrderPot_zero] using smoothPot_le_self L hm hβ (fun _ : Fin m => (0 : ℝ))

lemma smoothPot_comp_perm {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) (τ : Equiv.Perm (Fin m)) :
    smoothPot L β (x ∘ τ) = smoothPot L β x := by
  apply le_antisymm
  · refine le_ciInf fun y => ?_
    calc
      smoothPot L β (x ∘ τ) ≤ infConvObj L β (x ∘ τ) (y ∘ τ) :=
        smoothPot_le_obj L hm hβ (x ∘ τ) (y ∘ τ)
      _ = infConvObj L β x y := by
        unfold infConvObj
        rw [dyadicOrderPot_comp_perm]
        have hsub : (fun i => (x ∘ τ) i - (y ∘ τ) i) = (fun i => x i - y i) ∘ τ := rfl
        rw [hsub, lseSmooth_comp_perm]
  · refine le_ciInf fun y => ?_
    calc
      smoothPot L β x ≤ infConvObj L β x (y ∘ τ.symm) :=
        smoothPot_le_obj L hm hβ x (y ∘ τ.symm)
      _ = infConvObj L β (x ∘ τ) y := by
        unfold infConvObj
        rw [dyadicOrderPot_comp_perm]
        have hsub : (fun i => x i - (y ∘ τ.symm) i) = (fun i => (x ∘ τ) i - y i) ∘ τ.symm := by
          funext i; simp
        rw [hsub, lseSmooth_comp_perm]

/-- `lseSmooth` is non-increasing in `β > 0` by Jensen's inequality for `t ↦ t^(β₂/β₁)`. -/
lemma lseSmooth_antitone_beta {m : ℕ} (hm : 0 < m) (L : ℕ) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) (u : Fin m → ℝ) :
    lseSmooth L β₂ u ≤ lseSmooth L β₁ u := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hle
  unfold lseSmooth
  set p : ℝ := β₂ / β₁
  have hp : 1 ≤ p := (one_le_div hβ₁).2 hle
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ => t ^ p) :=
    convexOn_rpow hp
  have hweights_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ (1 : ℝ) / (m : ℝ) :=
    fun _ _ => by positivity
  have hweights_sum : ∑ _i ∈ (Finset.univ : Finset (Fin m)), (1 : ℝ) / (m : ℝ) = 1 := by
    simp [hm_pos.ne']
  have hmem : ∀ i ∈ (Finset.univ : Finset (Fin m)), Real.exp (u i / β₂) ∈ Set.Ici (0 : ℝ) :=
    fun i _ => (Real.exp_pos _).le
  have hjensen := hconv.map_sum_le hweights_nonneg hweights_sum hmem
  have hpow_eq : ∀ i : Fin m, (Real.exp (u i / β₂)) ^ p = Real.exp (u i / β₁) := by
    intro i
    rw [← Real.exp_mul]
    congr 1
    simp only [p]
    field_simp [hβ₁.ne', hβ₂.ne']
  have hlhs_eq : ∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) • Real.exp (u i / β₂) =
      (∑ i : Fin m, Real.exp (u i / β₂)) / (m : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum]; ring
  have hrhs_eq : ∑ i : Fin m, ((1 : ℝ) / (m : ℝ)) • (Real.exp (u i / β₂)) ^ p =
      (∑ i : Fin m, Real.exp (u i / β₁)) / (m : ℝ) := by
    simp_rw [smul_eq_mul, hpow_eq, ← Finset.mul_sum]; ring
  rw [hlhs_eq, hrhs_eq] at hjensen
  have hpos1 : 0 < (∑ i : Fin m, Real.exp (u i / β₂)) / (m : ℝ) := by
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact div_pos (Finset.sum_pos (fun i _ => Real.exp_pos _) hne) hm_pos
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos1 p) hjensen
  rw [Real.log_rpow hpos1] at hlog
  have hW : (0 : ℝ) ≤ (totalWeight L : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hW hβ₁.le)
  have hsimp : (totalWeight L : ℝ) * β₁ * (p * Real.log ((∑ i : Fin m,
      Real.exp (u i / β₂)) / (m : ℝ))) =
      (totalWeight L : ℝ) * β₂ * Real.log ((∑ i : Fin m, Real.exp (u i / β₂)) / (m : ℝ)) := by
    simp only [p]
    field_simp [hβ₁.ne']
  linarith

lemma smoothPot_antitone_beta {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hle : β₁ ≤ β₂) (x : Fin m → ℝ) :
    smoothPot L β₂ x ≤ smoothPot L β₁ x := by
  have hβ₂ : 0 < β₂ := lt_of_lt_of_le hβ₁ hle
  refine le_ciInf fun y => ?_
  calc
    smoothPot L β₂ x ≤ infConvObj L β₂ x y := smoothPot_le_obj L hm hβ₂ x y
    _ ≤ infConvObj L β₁ x y := by
      unfold infConvObj
      linarith [lseSmooth_antitone_beta (by omega) L hβ₁ hle (fun i => x i - y i)]

/-! ### 3. Explicit Dyadic Peeling & Algebraic Global Optimality Certificate -/

/-- Named exponential vector `v_i = exp(x_i / β)` for syntactic consistency. -/
noncomputable def expVec {m : ℕ} (β : ℝ) (x : Fin m → ℝ) (k : Fin m) : ℝ :=
  Real.exp (x k / β)

lemma expVec_pos {m : ℕ} (β : ℝ) (x : Fin m → ℝ) (k : Fin m) : 0 < expVec β x k :=
  Real.exp_pos _

lemma expVec_antitone {m : ℕ} {β : ℝ} (hβ : 0 < β) {x : Fin m → ℝ} (hx : Antitone x) :
    Antitone (expVec β x) := fun _ _ hij =>
  Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hx hij) hβ.le)

/-- Remaining weight `R_j = 2^(L+1) - 2^j = W - (2^j - 1)`. -/
def remWeight (L j : ℕ) : ℝ :=
  (2 : ℝ) ^ (L + 1) - (2 : ℝ) ^ j

lemma remWeight_zero (L : ℕ) : remWeight L 0 = (totalWeight L : ℝ) := by
  rw [remWeight, totalWeight_cast]; simp

lemma remWeight_eq_add {L j : ℕ} :
    remWeight L j = remWeight L (j + 1) + (2 : ℝ) ^ j := by
  unfold remWeight
  rw [pow_succ']
  ring

lemma remWeight_at_L (L : ℕ) : remWeight L L = (2 : ℝ) ^ L := by
  unfold remWeight
  rw [pow_succ']
  ring

lemma remWeight_pos {L j : ℕ} (hj : j ≤ L) : 0 < remWeight L j := by
  unfold remWeight
  have h1 : (2 : ℝ) ^ j < (2 : ℝ) ^ (L + 1) := by
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega)
  linarith

/-- Sum of `v k` over tail indices `k ≥ j`. -/
def tailSum {m : ℕ} (v : Fin m → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin m => j ≤ k.val), v k

lemma tailSum_pos {m : ℕ} {v : Fin m → ℝ} (hv : ∀ i, 0 < v i) {j : ℕ} (hj : j < m) :
    0 < tailSum v j := by
  unfold tailSum
  refine Finset.sum_pos (fun k _ => hv k) ⟨⟨j, hj⟩, ?_⟩
  simp

lemma tailSum_split {m : ℕ} (v : Fin m → ℝ) {j : ℕ} (hj : j < m) :
    tailSum v j = v ⟨j, hj⟩ + tailSum v (j + 1) := by
  unfold tailSum
  set S1 := Finset.univ.filter fun k : Fin m => j ≤ k.val
  set S2 := Finset.univ.filter fun k : Fin m => j + 1 ≤ k.val
  have hmem : (⟨j, hj⟩ : Fin m) ∉ S2 := by simp [S2]
  have hins : S1 = insert ⟨j, hj⟩ S2 := by
    ext k
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff]
    omega
  rw [hins, Finset.sum_insert hmem]

/-- Recursive peeling depth `d ≤ L` for positive descending weights `v`. -/
noncomputable def peelDepthAux {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m)
    (j : ℕ) (_hj : j ≤ L) : ℕ :=
  if hlt : j < L then
    if (2 : ℝ) ^ j * tailSum v j < remWeight L j * v ⟨j, by omega⟩ then
      peelDepthAux L v hm (j + 1) (by omega)
    else j
  else L
termination_by L - j

noncomputable def peelDepth {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m) : ℕ :=
  peelDepthAux L v hm 0 (Nat.zero_le L)

lemma peelDepthAux_le_L {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m)
    (j : ℕ) (hj : j ≤ L) :
    peelDepthAux L v hm j hj ≤ L := by
  unfold peelDepthAux
  split_ifs with hlt _
  · exact peelDepthAux_le_L L v hm (j + 1) (by omega)
  · exact hj
  · exact le_rfl
termination_by L - j

lemma peelDepth_le_L {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m) :
    peelDepth L v hm ≤ L :=
  peelDepthAux_le_L L v hm 0 (Nat.zero_le L)

lemma peelDepth_lt_m {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m) :
    peelDepth L v hm < m :=
  lt_of_le_of_lt (peelDepth_le_L L v hm) (by omega)

lemma peelDepthAux_spec {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m)
    (hv : ∀ i, 0 < v i) (j : ℕ) (hj : j ≤ L) :
    j ≤ peelDepthAux L v hm j hj ∧
    (∀ (k : ℕ) (hk : k < peelDepthAux L v hm j hj), j ≤ k →
      (2 : ℝ) ^ k * tailSum v k <
        remWeight L k * v ⟨k, lt_of_lt_of_le hk (le_trans (peelDepthAux_le_L L v hm j hj)
            (by omega))⟩) ∧
    remWeight L (peelDepthAux L v hm j hj) *
      v ⟨peelDepthAux L v hm j hj, lt_of_le_of_lt (peelDepthAux_le_L L v hm j hj) (by omega)⟩ ≤
      (2 : ℝ) ^ (peelDepthAux L v hm j hj) * tailSum v (peelDepthAux L v hm j hj) := by
  unfold peelDepthAux
  split_ifs with hlt hcond
  · have ih := peelDepthAux_spec L v hm hv (j + 1) (by omega)
    refine ⟨by omega, ?_, ih.2.2⟩
    intro k hk hjk
    by_cases hkj : k = j
    · subst hkj; exact hcond
    · exact ih.2.1 k hk (by omega)
  · refine ⟨le_rfl, fun k hk hjk => by omega, le_of_not_gt hcond⟩
  · have hjL : j = L := by omega
    subst hjL
    refine ⟨le_rfl, fun k hk hjk => by omega, ?_⟩
    have hrw : remWeight j j = (2 : ℝ) ^ j := remWeight_at_L j
    have hsingle : v ⟨j, by omega⟩ ≤ tailSum v j := by
      unfold tailSum
      exact Finset.single_le_sum (fun k _ => (hv k).le) (by simp)
    calc
      remWeight j j * v ⟨j, by omega⟩
        = (2 : ℝ) ^ j * v ⟨j, by omega⟩ := by rw [hrw]
      _ ≤ (2 : ℝ) ^ j * tailSum v j := mul_le_mul_of_nonneg_left hsingle (by positivity)
termination_by L - j

lemma peelDepth_spec {m : ℕ} (L : ℕ) (v : Fin m → ℝ) (hm : L + 1 ≤ m)
    (hv : ∀ i, 0 < v i) :
    (∀ (k : ℕ) (hk : k < peelDepth L v hm),
      (2 : ℝ) ^ k * tailSum v k <
        remWeight L k * v ⟨k, lt_trans hk (peelDepth_lt_m L v hm)⟩) ∧
    remWeight L (peelDepth L v hm) * v ⟨peelDepth L v hm, peelDepth_lt_m L v hm⟩ ≤
      (2 : ℝ) ^ (peelDepth L v hm) * tailSum v (peelDepth L v hm) := by
  have h := peelDepthAux_spec L v hm hv 0 (Nat.zero_le L)
  exact ⟨fun k hk => h.2.1 k hk (Nat.zero_le k), h.2.2⟩

/-- Explicit peeled weights on descending-sorted `x : Fin m → ℝ`. -/
noncomputable def peelWeightsSorted {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (β : ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  let v := expVec β x
  let d := peelDepth L v hm
  if i.val < d then (2 : ℝ) ^ i.val else remWeight L d * v i / tailSum v d

lemma peelWeightsSorted_props {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    {x : Fin m → ℝ} (hx : Antitone x) :
    let d := peelDepth L (expVec β x) hm
    let p := peelWeightsSorted L hm β x
    d ≤ L ∧
    (∀ i, 0 < p i) ∧
    (∑ i : Fin m, p i = (totalWeight L : ℝ)) ∧
    (∀ i : Fin m, i.val < d → p i = (2 : ℝ) ^ i.val) ∧
    (∀ i : Fin m, d ≤ i.val → p i ≤ (2 : ℝ) ^ d) := by
  set v := expVec β x
  have hv_pos : ∀ i, 0 < v i := expVec_pos β x
  have hv_anti : Antitone v := expVec_antitone hβ hx
  set d := peelDepth L v hm
  have hdL : d ≤ L := peelDepth_le_L L v hm
  have hspec := peelDepth_spec L v hm hv_pos
  have htd_pos : 0 < tailSum v d := tailSum_pos hv_pos (by omega)
  have hRd_pos : 0 < remWeight L d := remWeight_pos hdL
  refine ⟨hdL, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold peelWeightsSorted
    dsimp only
    change 0 < (if i.val < d then (2 : ℝ) ^ i.val else remWeight L d * v i / tailSum v d)
    split_ifs
    · positivity
    · exact div_pos (mul_pos hRd_pos (hv_pos i)) htd_pos
  · unfold peelWeightsSorted
    dsimp only
    change ∑ i : Fin m, (if i.val < d then (2 : ℝ) ^ i.val else remWeight L d *
        v i / tailSum v d) = _
    rw [Finset.sum_ite]
    have hhead_sum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < d), (2 : ℝ) ^ i.val =
          (2 : ℝ) ^ d - 1 := by
      have hbij :
          ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val < d), (2 : ℝ) ^ i.val =
          ∑ k ∈ Finset.range d, (2 : ℝ) ^ k := by
        refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; exact hi.2
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨k, by omega⟩, ?_, rfl⟩
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hk⟩
        · intro i _; rfl
      rw [hbij]
      clear hbij
      induction d with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ']; ring
    have htail_filter :
        (Finset.univ.filter fun i : Fin m => ¬ i.val < d) =
          (Finset.univ.filter fun i : Fin m => d ≤ i.val) := by
      ext i; simp
    have htail_sum :
        ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val < d),
            remWeight L d * v i / tailSum v d = remWeight L d := by
      rw [htail_filter]
      simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
      change remWeight L d * (tailSum v d / tailSum v d) = remWeight L d
      rw [div_self htd_pos.ne', mul_one]
    rw [hhead_sum, htail_sum, remWeight, totalWeight_cast]
    ring
  · intro i hi
    unfold peelWeightsSorted
    dsimp only
    change (if i.val < d then (2 : ℝ) ^ i.val else remWeight L d * v i /
        tailSum v d) = (2 : ℝ) ^ i.val
    simp [hi]
  · intro i hi
    unfold peelWeightsSorted
    dsimp only
    change (if i.val < d then (2 : ℝ) ^ i.val else remWeight L d * v i / tailSum v d) ≤ (2 : ℝ) ^ d
    have hnot : ¬ i.val < d := by omega
    simp only [hnot, ↓reduceIte]
    rw [div_le_iff₀ htd_pos]
    calc
      remWeight L d * v i ≤ remWeight L d * v ⟨d, peelDepth_lt_m L v hm⟩ :=
        mul_le_mul_of_nonneg_left (hv_anti hi) hRd_pos.le
      _ ≤ (2 : ℝ) ^ d * tailSum v d := hspec.2

/-- Rearrangement inequality for `∑ exp((x_i - v_i)/β)` when `x` is antitone. -/
lemma sum_exp_sortedDesc_le {m : ℕ} {β : ℝ} (hβ : 0 < β) {x : Fin m → ℝ}
    (hx : Antitone x) (v : Fin m → ℝ) :
    ∑ i : Fin m, Real.exp ((x i - sortedDesc v i) / β) ≤
      ∑ i : Fin m, Real.exp ((x i - v i) / β) := by
  let a : Fin m → ℝ := fun i => Real.exp (x i / β)
  let b : Fin m → ℝ := fun i => Real.exp (-(sortedDesc v i) / β)
  have ha : Antitone a := fun i j hij =>
    Real.exp_le_exp.2 (div_le_div_of_nonneg_right (hx hij) hβ.le)
  have hb : Monotone b := fun i j hij => by
    have h1 : sortedDesc v j ≤ sortedDesc v i := sortedDesc_antitone v hij
    exact Real.exp_le_exp.2 (div_le_div_of_nonneg_right (by linarith) hβ.le)
  have hanti : Antivary a b := by
    intro i j hbij
    have hij : i ≤ j := by
      by_contra hgt
      push Not at hgt
      exact not_le_of_gt hbij (hb (le_of_lt hgt))
    exact ha hij
  let σ : Equiv.Perm (Fin m) := (descPerm v).symm
  have hrearr := hanti.sum_mul_le_sum_mul_comp_perm (σ := σ)
  have hrew1 : ∀ i : Fin m, Real.exp ((x i - sortedDesc v i) / β) = a i * b i := by
    intro i
    simp only [a, b, ← Real.exp_add]; congr 1; ring
  have hrew2 : ∀ i : Fin m, Real.exp ((x i - v i) / β) = a i * b (σ i) := by
    intro i
    simp only [a, b, σ, sortedDesc, Function.comp_apply, Equiv.apply_symm_apply, ← Real.exp_add]
    congr 1; ring
  simp_rw [hrew1, hrew2]
  exact hrearr

/-- Summation by parts identity for a zero-sum vector `a : Fin m → ℝ`. -/
lemma sum_mul_eq_sum_partial_diff {m : ℕ} (hm : 0 < m) (a b : Fin m → ℝ)
    (hsum : ∑ i : Fin m, a i = 0) :
    ∑ i : Fin m, a i * b i =
      ∑ j : Fin (m - 1),
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val), a i) *
        (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩) := by
  let f : ℕ → ℝ := fun k => if hk : k < m then b ⟨k, hk⟩ else 0
  have htele : ∀ (i : Fin m),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => i.val ≤ j.val),
        (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩) =
      b i - b ⟨m - 1, by omega⟩ := by
    intro i
    have hbij :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => i.val ≤ j.val),
          (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩) =
        ∑ k ∈ Finset.Ico i.val (m - 1), (f k - f (k + 1)) := by
      refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_filter] at hj; rw [Finset.mem_Ico]; exact ⟨hj.2, j.isLt⟩
      · intro j₁ _ j₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_Ico] at hk
        refine ⟨⟨k, hk.2⟩, ?_, rfl⟩
        rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hk.1⟩
      · intro j _
        simp only [f, show j.val < m by omega, show j.val + 1 < m by omega, ↓reduceDIte]
    rw [hbij]
    have hle : i.val ≤ m - 1 := by omega
    have hsum_ico : ∀ (n : ℕ), i.val ≤ n →
        ∑ k ∈ Finset.Ico i.val n, (f k - f (k + 1)) = f i.val - f n := by
      intro n hn
      induction n with
      | zero =>
        have hi0 : i.val = 0 := by omega
        simp [hi0]
      | succ n ih =>
        by_cases heq : i.val = n + 1
        · simp [heq]
        · have hle' : i.val ≤ n := by omega
          rw [Finset.sum_Ico_succ_top hle', ih hle']
          ring
    rw [hsum_ico (m - 1) hle]
    simp only [f, i.isLt, show m - 1 < m by omega, ↓reduceDIte]
  have hrhs' :
      ∑ j : Fin (m - 1),
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val), a i) *
        (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩) =
      ∑ i : Fin m, a i * (b i - b ⟨m - 1, by omega⟩) := by
    calc
      ∑ j : Fin (m - 1),
          (∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val), a i) *
          (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩)
        = ∑ j : Fin (m - 1), ∑ i : Fin m,
            if i.val ≤ j.val then a i * (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩) else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> ring
      _ = ∑ i : Fin m, ∑ j : Fin (m - 1),
            if i.val ≤ j.val then a i * (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩) else 0 :=
          Finset.sum_comm
      _ = ∑ i : Fin m, a i *
            (∑ j ∈ Finset.univ.filter (fun j : Fin (m - 1) => i.val ≤ j.val),
              (b ⟨j.val, by omega⟩ - b ⟨j.val + 1, by omega⟩)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> ring
      _ = ∑ i : Fin m, a i * (b i - b ⟨m - 1, by omega⟩) := by
          refine Finset.sum_congr rfl fun i _ => by rw [htele i]
  rw [hrhs']
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]

/-- Explicit candidate global minimizer `y*_i = x_i - β log p_i` on descending `x`. -/
noncomputable def peelMinimizerSorted {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (β : ℝ)
    (x : Fin m → ℝ) (i : Fin m) : ℝ :=
  x i - β * Real.log (peelWeightsSorted L hm β x i)

/-- **Lemma (Exact Global Optimality of Peeling Minimizer, Section 6.5).**
For antitone `x : Fin m → ℝ` and `β > 0`, `y* = peelMinimizerSorted L hm β x`
is antitone, constant on the tail `i ≥ d`, and attains the exact global infimum
`smoothPot L β x = infConvObj L β x y*`. -/
theorem peelMinimizerSorted_spec {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    {x : Fin m → ℝ} (hx : Antitone x) :
    let d := peelDepth L (expVec β x) hm
    let yStar := peelMinimizerSorted L hm β x
    Antitone yStar ∧
    (∀ i j : Fin m, d ≤ i.val → d ≤ j.val → yStar i = yStar j) ∧
    smoothPot L β x = infConvObj L β x yStar := by
  set v := expVec β x
  have hv_pos : ∀ i, 0 < v i := expVec_pos β x
  set d := peelDepth L v hm
  set p := peelWeightsSorted L hm β x
  set yStar := peelMinimizerSorted L hm β x
  have hspec := peelDepth_spec L v hm hv_pos
  have hp := peelWeightsSorted_props L hm hβ hx
  have hdL : d ≤ L := hp.1
  have hp_pos : ∀ i, 0 < p i := hp.2.1
  have hp_sum : ∑ i : Fin m, p i = (totalWeight L : ℝ) := hp.2.2.1
  have hp_head : ∀ i : Fin m, i.val < d → p i = (2 : ℝ) ^ i.val := hp.2.2.2.1
  have hp_tail : ∀ i : Fin m, d ≤ i.val → p i ≤ (2 : ℝ) ^ d := hp.2.2.2.2
  have htd_pos : 0 < tailSum v d := tailSum_pos hv_pos (by omega)
  have hRd_pos : 0 < remWeight L d := remWeight_pos hdL
  -- Tail value of yStar is constant: `β * log (tailSum v d / remWeight L d)`
  have htail_y : ∀ i : Fin m, d ≤ i.val →
      yStar i = β * Real.log (tailSum v d / remWeight L d) := by
    intro i hi
    have hpi : p i = remWeight L d * v i / tailSum v d := by
      unfold p peelWeightsSorted
      dsimp only
      change (if i.val < d then (2 : ℝ) ^ i.val else remWeight L d * v i / tailSum v d) = _
      have hnot : ¬ i.val < d := by omega
      simp [hnot]
    change x i - β * Real.log (p i) = _
    rw [hpi]
    have hlog_eq : Real.log (remWeight L d * v i / tailSum v d) =
        x i / β - Real.log (tailSum v d / remWeight L d) := by
      have hrew : remWeight L d * v i / tailSum v d =
          v i / (tailSum v d / remWeight L d) := by
        field_simp [hRd_pos.ne', htd_pos.ne']
      rw [hrew, Real.log_div (hv_pos i).ne' (div_pos htd_pos hRd_pos).ne']
      simp only [v, expVec, Real.log_exp]
    rw [hlog_eq]
    field_simp [hβ.ne']
    ring
  -- Adjacent descending inequality `yStar (k+1) ≤ yStar k`
  have hadj : ∀ k : ℕ, (hk : k + 1 < m) → yStar ⟨k + 1, hk⟩ ≤ yStar ⟨k, by omega⟩ := by
    intro k hk
    by_cases h1 : k + 1 < d
    · have hk_lt : k < d := by omega
      change x ⟨k + 1, hk⟩ - β * Real.log (p ⟨k + 1, hk⟩) ≤
        x ⟨k, by omega⟩ - β * Real.log (p ⟨k, by omega⟩)
      have hp1 : p ⟨k, by omega⟩ = (2 : ℝ) ^ k := by
        simpa using hp_head ⟨k, by omega⟩ hk_lt
      have hp2 : p ⟨k + 1, hk⟩ = (2 : ℝ) ^ (k + 1) := by
        simpa using hp_head ⟨k + 1, hk⟩ h1
      rw [hp1, hp2]
      have hxle : x ⟨k + 1, hk⟩ ≤ x ⟨k, by omega⟩ := hx (Nat.le_succ k)
      have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (k + 1) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
      have hlog : Real.log ((2 : ℝ) ^ k) ≤ Real.log ((2 : ℝ) ^ (k + 1)) :=
        Real.log_le_log (by positivity) hpow
      nlinarith
    · by_cases h2 : k < d
      · have hkd : k + 1 = d := by omega
        rw [htail_y ⟨k + 1, hk⟩ (show d ≤ k + 1 by omega)]
        change β * Real.log (tailSum v d / remWeight L d) ≤
          x ⟨k, by omega⟩ - β * Real.log (p ⟨k, by omega⟩)
        have hpk : p ⟨k, by omega⟩ = (2 : ℝ) ^ k := by
          simpa using hp_head ⟨k, by omega⟩ h2
        rw [hpk]
        have hpeel := hspec.1 k h2
        rw [tailSum_split v (by omega), remWeight_eq_add] at hpeel
        have hpeel' : (2 : ℝ) ^ k * tailSum v (k + 1) < remWeight L (k + 1) * v ⟨k, by omega⟩ := by
          linarith
        rw [hkd] at hpeel'
        have hdiv : tailSum v d / remWeight L d < v ⟨k, by omega⟩ / (2 : ℝ) ^ k := by
          rw [div_lt_div_iff₀ hRd_pos (by positivity)]
          linarith
        have hlog := Real.log_lt_log (div_pos htd_pos hRd_pos) hdiv
        rw [Real.log_div (hv_pos _).ne' (by positivity)] at hlog
        simp only [v, expVec, Real.log_exp] at hlog
        have hmul := mul_lt_mul_of_pos_left hlog hβ
        have hsimp : β * (x ⟨k, by omega⟩ / β - Real.log ((2 : ℝ) ^ k)) =
            x ⟨k, by omega⟩ - β * Real.log ((2 : ℝ) ^ k) := by
          field_simp [hβ.ne']
        linarith
      · rw [htail_y ⟨k, by omega⟩ (show d ≤ k by omega),
          htail_y ⟨k + 1, hk⟩ (show d ≤ k + 1 by omega)]
  have hy_anti : Antitone yStar := by
    intro i j hij
    have hstep : ∀ n : ℕ, (hn : i.val + n < m) → yStar ⟨i.val + n, hn⟩ ≤ yStar i := by
      intro n
      induction n with
      | zero => intro _; exact le_rfl
      | succ n ih =>
        intro hn
        exact le_trans (hadj (i.val + n) hn) (ih (by omega))
    have h := hstep (j.val - i.val) (by omega)
    have hfin : (⟨i.val + (j.val - i.val), by omega⟩ : Fin m) = j := Fin.ext (by
      show i.val + (j.val - i.val) = j.val; omega)
    simpa [hfin] using h
  refine ⟨hy_anti, fun i j hi hj => by rw [htail_y i hi, htail_y j hj], ?_⟩
  -- Global optimality: `smoothPot L β x = infConvObj L β x yStar`
  apply le_antisymm
  · exact smoothPot_le_obj L hm hβ x yStar
  · refine le_ciInf fun u => ?_
    set v0 := sortedDesc u
    have hv0_anti : Antitone v0 := sortedDesc_antitone u
    have hobj_rearr : infConvObj L β x v0 ≤ infConvObj L β x u := by
      unfold infConvObj
      have hF : dyadicOrderPot L v0 = dyadicOrderPot L u := by
        unfold v0 sortedDesc
        exact dyadicOrderPot_comp_perm L u (descPerm u)
      rw [hF]
      have hlse : lseSmooth L β (fun i => x i - v0 i) ≤ lseSmooth L β (fun i => x i - u i) := by
        unfold lseSmooth
        have hWβ : 0 ≤ (totalWeight L : ℝ) * β := by
          have : (0 : ℝ) ≤ (totalWeight L : ℝ) := Nat.cast_nonneg _
          positivity
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hpos : 0 < (∑ i : Fin m, Real.exp ((x i - v0 i) / β)) / (m : ℝ) := by
          have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
          exact div_pos (Finset.sum_pos (fun i _ => Real.exp_pos _) hne) hm_pos
        exact mul_le_mul_of_nonneg_left
          (Real.log_le_log hpos (div_le_div_of_nonneg_right
              (sum_exp_sortedDesc_le hβ hx u) hm_pos.le))
          hWβ
      linarith
    refine le_trans ?_ hobj_rearr
    have hexp_yStar : ∀ i : Fin m, Real.exp ((x i - yStar i) / β) = p i := by
      intro i
      change Real.exp ((x i - (x i - β * Real.log (p i))) / β) = p i
      have harg : (x i - (x i - β * Real.log (p i))) / β = Real.log (p i) := by
        field_simp [hβ.ne']; ring
      rw [harg, Real.exp_log (hp_pos i)]
    have hWpos : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hjensen :
        Real.exp (∑ i : Fin m, (p i / (totalWeight L : ℝ)) * ((yStar i - v0 i) / β)) ≤
          ∑ i : Fin m, (p i / (totalWeight L : ℝ)) * Real.exp ((yStar i - v0 i) / β) := by
      have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin m)), (0 : ℝ) ≤ p i / (totalWeight L : ℝ) :=
        fun i _ => div_nonneg (hp_pos i).le hWpos.le
      have hw1 : ∑ i ∈ (Finset.univ : Finset (Fin m)), p i / (totalWeight L : ℝ) = 1 := by
        rw [← Finset.sum_div, hp_sum, div_self hWpos.ne']
      simpa only [smul_eq_mul] using
        convexOn_exp.map_sum_le hw0 hw1 (fun _ _ => Set.mem_univ _)
    have hrhs_jensen :
        ∑ i : Fin m, (p i / (totalWeight L : ℝ)) * Real.exp ((yStar i - v0 i) / β) =
          (∑ i : Fin m, Real.exp ((x i - v0 i) / β)) / (totalWeight L : ℝ) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hexp_yStar i]
      have hmul : Real.exp ((x i - yStar i) / β) * Real.exp ((yStar i - v0 i) / β) =
          Real.exp ((x i - v0 i) / β) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [div_mul_eq_mul_div, hmul]
    rw [hrhs_jensen] at hjensen
    have hlog_jensen := Real.log_le_log (Real.exp_pos _) hjensen
    rw [Real.log_exp] at hlog_jensen
    have hlse_diff :
        ∑ i : Fin m, p i * (yStar i - v0 i) ≤
          lseSmooth L β (fun i => x i - v0 i) - lseSmooth L β (fun i => x i - yStar i) := by
      unfold lseSmooth
      dsimp only
      have hsum_yStar : ∑ i : Fin m, Real.exp ((x i - yStar i) / β) = (totalWeight L : ℝ) := by
        simp_rw [hexp_yStar]; exact hp_sum
      rw [hsum_yStar]
      have hsum_v0_pos : 0 < ∑ i : Fin m, Real.exp ((x i - v0 i) / β) := by
        have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        exact Finset.sum_pos (fun i _ => Real.exp_pos _) hne
      have hlog_sub :
          Real.log ((∑ i : Fin m, Real.exp ((x i - v0 i) / β)) / (m : ℝ)) -
          Real.log ((totalWeight L : ℝ) / (m : ℝ)) =
          Real.log ((∑ i : Fin m, Real.exp ((x i - v0 i) / β)) / (totalWeight L : ℝ)) := by
        rw [← Real.log_div (div_pos hsum_v0_pos hm_pos).ne' (div_pos hWpos hm_pos).ne']
        congr 1; field_simp [hm_pos.ne', hWpos.ne']
      have hmul := mul_le_mul_of_nonneg_left hlog_jensen (mul_nonneg hWpos.le hβ.le)
      have hlhs_simp :
          (totalWeight L : ℝ) * β *
            (∑ i : Fin m, (p i / (totalWeight L : ℝ)) * ((yStar i - v0 i) / β)) =
          ∑ i : Fin m, p i * (yStar i - v0 i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hWpos.ne', hβ.ne']
      rw [hlhs_simp] at hmul
      rw [← mul_sub, hlog_sub]
      exact hmul
    have hF_diff :
        dyadicOrderPot L v0 - dyadicOrderPot L yStar =
          ∑ i : Fin m, orderWeight L i.val * (v0 i - yStar i) := by
      rw [dyadicOrderPot_of_antitone L hv0_anti, dyadicOrderPot_of_antitone L hy_anti,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hcomb :
        ∑ i : Fin m, (orderWeight L i.val - p i) * (v0 i - yStar i) ≤
          infConvObj L β x v0 - infConvObj L β x yStar := by
      unfold infConvObj
      have hlin :
          ∑ i : Fin m, (orderWeight L i.val - p i) * (v0 i - yStar i) =
            (∑ i : Fin m, orderWeight L i.val * (v0 i - yStar i)) +
            (∑ i : Fin m, p i * (yStar i - v0 i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hzero_sum : ∑ i : Fin m, (orderWeight L i.val - p i) = 0 := by
      rw [Finset.sum_sub_distrib, sum_orderWeight L hm, hp_sum, sub_self]
    have hsbp := sum_mul_eq_sum_partial_diff (by omega)
      (fun i : Fin m => orderWeight L i.val - p i) (fun i => v0 i - yStar i) hzero_sum
    have hnonneg : 0 ≤ ∑ i : Fin m, (orderWeight L i.val - p i) * (v0 i - yStar i) := by
      rw [hsbp]
      refine Finset.sum_nonneg fun j _ => ?_
      set Cj := ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val),
        (orderWeight L i.val - p i)
      by_cases hj_lt_d : j.val < d
      · have hCj0 : Cj = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_filter] at hi
          have hi_lt : i.val < d := lt_of_le_of_lt hi.2 hj_lt_d
          have hi_le : i.val ≤ L := by omega
          rw [hp_head i hi_lt]
          simp [orderWeight, hi_le]
        simp [hCj0]
      · have hj_ge_d : d ≤ j.val := Nat.le_of_not_lt hj_lt_d
        have hy_eq : yStar ⟨j.val, by omega⟩ = yStar ⟨j.val + 1, by omega⟩ := by
          rw [htail_y ⟨j.val, by omega⟩ (show d ≤ j.val by omega),
            htail_y ⟨j.val + 1, by omega⟩ (show d ≤ j.val + 1 by omega)]
        have hv_diff : 0 ≤ (v0 ⟨j.val, by omega⟩ - yStar ⟨j.val, by omega⟩) -
            (v0 ⟨j.val + 1, by omega⟩ - yStar ⟨j.val + 1, by omega⟩) := by
          have : v0 ⟨j.val + 1, by omega⟩ ≤ v0 ⟨j.val, by omega⟩ := hv0_anti (Nat.le_succ j.val)
          linarith
        have hCj_nonneg : 0 ≤ Cj := by
          by_cases hjL : j.val ≤ L
          · refine Finset.sum_nonneg fun i hi => ?_
            rw [Finset.mem_filter] at hi
            have hiL : i.val ≤ L := le_trans hi.2 hjL
            by_cases hid : i.val < d
            · rw [hp_head i hid]; simp [orderWeight, hiL]
            · have hid' : d ≤ i.val := Nat.le_of_not_lt hid
              have hwi : orderWeight L i.val = (2 : ℝ) ^ i.val := by simp [orderWeight, hiL]
              have h2le : (2 : ℝ) ^ d ≤ (2 : ℝ) ^ i.val := by
                exact_mod_cast Nat.pow_le_pow_right (by norm_num) hid'
              have hpi := hp_tail i hid'
              linarith
          · have hcomp :
                Cj + ∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val),
                  (orderWeight L i.val - p i) = 0 := by
              have hdisj : Disjoint
                  (Finset.univ.filter fun i : Fin m => i.val ≤ j.val)
                  (Finset.univ.filter fun i : Fin m => j.val < i.val) := by
                rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
              have hunion :
                  (Finset.univ.filter fun i : Fin m => i.val ≤ j.val) ∪
                  (Finset.univ.filter fun i : Fin m => j.val < i.val) = Finset.univ := by
                ext i; simp; omega
              rw [← Finset.sum_union hdisj, hunion]
              exact hzero_sum
            have htail_p :
                ∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val),
                  (orderWeight L i.val - p i) =
                -∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val), p i := by
              rw [← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Finset.mem_filter] at hi
              have hnotL : ¬ i.val ≤ L := by omega
              simp [orderWeight, hnotL]
            have hp_nonneg : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => j.val < i.val), p i :=
              Finset.sum_nonneg fun i _ => (hp_pos i).le
            linarith
        exact mul_nonneg hCj_nonneg hv_diff
    linarith

/-! ### 4. Peeling-Greedy Strategy and Exact One-Step Potential Bounds -/

/-- Explicit peeled-and-balanced sign vector on arbitrary `x : Fin m → ℝ`. -/
noncomputable def peelingSign {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (β : ℝ) (x : Fin m → ℝ) :
    Fin m → Bool :=
  let σ := descPerm x
  let xSort := sortedDesc x
  let d := peelDepth L (expVec β xSort) hm
  let hd : d ≤ m := le_trans (peelDepth_le_L L (expVec β xSort) hm) (by omega)
  let pSort := peelWeightsSorted L hm β xSort
  let sSort := greedySignsSorted pSort d hd
  fun i => sSort (σ.symm i)

/-- Weighted imbalance `δ = ∑ p_i s_i` for `peelingSign`. -/
noncomputable def peelingDelta {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) (β : ℝ) (x : Fin m → ℝ) : ℝ :=
  let xSort := sortedDesc x
  let d := peelDepth L (expVec β xSort) hm
  let hd : d ≤ m := le_trans (peelDepth_le_L L (expVec β xSort) hm) (by omega)
  let pSort := peelWeightsSorted L hm β xSort
  ∑ j : Fin m, pSort j * signVal (greedySignsSorted pSort d hd j)

lemma abs_peelingDelta_le_one {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) :
    |peelingDelta L hm β x| ≤ 1 := by
  have hp := peelWeightsSorted_props L hm hβ (sortedDesc_antitone x)
  exact abs_sum_greedySignsSorted_le_one
    (peelWeightsSorted L hm β (sortedDesc x))
    (peelDepth L (expVec β (sortedDesc x)) hm)
    (le_trans (peelDepth_le_L L (expVec β (sortedDesc x)) hm) (by omega))
    hp.2.2.2.1
    (fun j hj => ⟨(hp.2.1 j).le, hp.2.2.2.2 j hj⟩)

lemma exp_mul_signVal (α : ℝ) (b : Bool) :
    Real.exp (signVal b * α) = Real.cosh α + signVal b * Real.sinh α := by
  cases b
  · simp only [signVal_false, neg_one_mul, Real.cosh_eq, Real.sinh_eq]; ring
  · simp only [signVal_true, one_mul, Real.cosh_eq, Real.sinh_eq]; ring

/-- **Lemma (Exact One-Step Log-Cosh Potential Bound).** -/
theorem smoothPot_step_exact {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) (b : Bool) :
    let s := peelingSign L hm β x
    let δ := peelingDelta L hm β x
    smoothPot L β (fun i => x i + signVal b * signVal (s i)) - smoothPot L β x ≤
      (totalWeight L : ℝ) * β *
        Real.log (Real.cosh (1 / β) + (signVal b * δ /
            (totalWeight L : ℝ)) * Real.sinh (1 / β)) := by
  set σ := descPerm x
  set xSort := sortedDesc x
  set s := peelingSign L hm β x
  set δ := peelingDelta L hm β x
  set d := peelDepth L (expVec β xSort) hm
  have hd : d ≤ m := le_trans (peelDepth_le_L L (expVec β xSort) hm) (by omega)
  set pSort := peelWeightsSorted L hm β xSort
  set sSort := greedySignsSorted pSort d hd
  set yStar := peelMinimizerSorted L hm β xSort
  have hopt := peelMinimizerSorted_spec L hm hβ (sortedDesc_antitone x)
  have hp := peelWeightsSorted_props L hm hβ (sortedDesc_antitone x)
  have hp_pos : ∀ j, 0 < pSort j := hp.2.1
  have hp_sum : ∑ j : Fin m, pSort j = (totalWeight L : ℝ) := hp.2.2.1
  have hWpos : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hG_x : smoothPot L β x = infConvObj L β xSort yStar := by
    rw [← smoothPot_comp_perm L hm hβ x σ]
    exact hopt.2.2
  have hG_next :
      smoothPot L β (fun i => x i + signVal b * signVal (s i)) ≤
        infConvObj L β (fun j => xSort j + signVal b * signVal (sSort j)) yStar := by
    rw [← smoothPot_comp_perm L hm hβ (fun i => x i + signVal b * signVal (s i)) σ]
    have hcomp :
        ((fun i => x i + signVal b * signVal (s i)) ∘ σ) =
          fun j => xSort j + signVal b * signVal (sSort j) := by
      funext j
      simp [s, peelingSign, σ, xSort, sortedDesc, sSort, pSort, d]
    rw [hcomp]
    exact smoothPot_le_obj L hm hβ _ yStar
  have hdiff :
      infConvObj L β (fun j => xSort j + signVal b * signVal (sSort j)) yStar -
        infConvObj L β xSort yStar =
      (totalWeight L : ℝ) * β *
        Real.log (Real.cosh (1 / β) + (signVal b * δ /
            (totalWeight L : ℝ)) * Real.sinh (1 / β)) := by
    unfold infConvObj lseSmooth
    dsimp only
    have hexp0 : ∀ j : Fin m, Real.exp ((xSort j - yStar j) / β) = pSort j := by
      intro j
      change Real.exp ((xSort j - (xSort j - β * Real.log (pSort j))) / β) = pSort j
      have harg : (xSort j - (xSort j - β * Real.log (pSort j))) / β = Real.log (pSort j) := by
        field_simp [hβ.ne']; ring
      rw [harg, Real.exp_log (hp_pos j)]
    have hsum0 : ∑ j : Fin m, Real.exp ((xSort j - yStar j) / β) = (totalWeight L : ℝ) := by
      simp_rw [hexp0]; exact hp_sum
    have hsum1 :
        ∑ j : Fin m, Real.exp (((xSort j + signVal b * signVal (sSort j)) - yStar j) / β) =
          (totalWeight L : ℝ) *
            (Real.cosh (1 / β) + (signVal b * δ / (totalWeight L : ℝ)) * Real.sinh (1 / β)) := by
      have hterm : ∀ j : Fin m,
          Real.exp (((xSort j + signVal b * signVal (sSort j)) - yStar j) / β) =
            pSort j * (Real.cosh (1 / β) + signVal b * signVal (sSort j) * Real.sinh (1 / β)) := by
        intro j
        have hsplit : ((xSort j + signVal b * signVal (sSort j)) - yStar j) / β =
            (xSort j - yStar j) / β + signVal (b == sSort j) * (1 / β) := by
          cases b <;> cases sSort j <;> simp [signVal] <;> ring
        rw [hsplit, Real.exp_add, hexp0 j, exp_mul_signVal]
        cases b <;> cases sSort j <;> simp [signVal]
      simp_rw [hterm, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum]
      have hδ_term :
          ∑ j : Fin m, pSort j * (signVal b * signVal (sSort j) * Real.sinh (1 / β)) =
            signVal b * δ * Real.sinh (1 / β) := by
        have hrew : ∀ j : Fin m,
            pSort j * (signVal b * signVal (sSort j) * Real.sinh (1 / β)) =
              (signVal b * Real.sinh (1 / β)) * (pSort j * signVal (sSort j)) := by
          intro j; ring
        simp_rw [hrew, ← Finset.mul_sum]
        change signVal b * Real.sinh (1 / β) * δ = signVal b * δ * Real.sinh (1 / β)
        ring
      rw [hδ_term]
      field_simp [hWpos.ne']
    rw [hsum0, hsum1]
    have hcosh_pos : 0 < Real.cosh (1 / β) + (signVal b * δ /
        (totalWeight L : ℝ)) * Real.sinh (1 / β) := by
      have hδ_le : |signVal b * δ / (totalWeight L : ℝ)| ≤ 1 := by
        rw [abs_div, abs_mul, abs_signVal, one_mul, abs_of_pos hWpos, div_le_one hWpos]
        have h1 : |δ| ≤ 1 := abs_peelingDelta_le_one L hm hβ x
        have hW1 : (1 : ℝ) ≤ (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
        linarith
      have hsinh_nn : 0 ≤ Real.sinh (1 / β) := sinh_nonneg_of_nonneg (by positivity)
      have hneg : -Real.sinh (1 / β) ≤ (signVal b * δ /
          (totalWeight L : ℝ)) * Real.sinh (1 / β) := by
        have := (abs_le.1 hδ_le).1
        nlinarith
      have hexp_pos : 0 < Real.exp (-(1 / β)) := Real.exp_pos _
      have hdiff_cs : Real.cosh (1 / β) - Real.sinh (1 / β) = Real.exp (-(1 / β)) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      linarith
    have hlog_eq :
        Real.log ((totalWeight L : ℝ) *
          (Real.cosh (1 / β) + (signVal b * δ / (totalWeight L : ℝ)) *
              Real.sinh (1 / β)) / (m : ℝ)) -
        Real.log ((totalWeight L : ℝ) / (m : ℝ)) =
        Real.log (Real.cosh (1 / β) + (signVal b * δ /
            (totalWeight L : ℝ)) * Real.sinh (1 / β)) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hm_pos.ne', hWpos.ne']
    have hcancel :
        dyadicOrderPot L yStar + (totalWeight L : ℝ) * β *
          Real.log ((totalWeight L : ℝ) *
            (Real.cosh (1 / β) + (signVal b * δ / (totalWeight L : ℝ)) *
                Real.sinh (1 / β)) / (m : ℝ)) -
        (dyadicOrderPot L yStar + (totalWeight L : ℝ) * β *
            Real.log ((totalWeight L : ℝ) / (m : ℝ))) =
        (totalWeight L : ℝ) * β *
          (Real.log ((totalWeight L : ℝ) *
            (Real.cosh (1 / β) + (signVal b * δ / (totalWeight L : ℝ)) *
                Real.sinh (1 / β)) / (m : ℝ)) -
           Real.log ((totalWeight L : ℝ) / (m : ℝ))) := by ring
    rw [hcancel, hlog_eq]
  linarith

/-- Elementary 1D bound `log(cosh α + u sinh α) ≤ u α + α² / 2` for `α ≥ 0` and `|u| ≤ 1`. -/
lemma log_cosh_add_mul_sinh_le {α u : ℝ} (hα : 0 ≤ α) (hu : |u| ≤ 1) :
    Real.log (Real.cosh α + u * Real.sinh α) ≤ u * α + α ^ 2 / 2 := by
  have hpos : ∀ t : ℝ, 0 < Real.cosh t + u * Real.sinh t := by
    intro t
    have hrew : Real.cosh t + u * Real.sinh t =
        ((1 + u) * Real.exp t + (1 - u) * Real.exp (-t)) / 2 := by
      rw [Real.cosh_eq, Real.sinh_eq]; ring
    rw [hrew]
    have hu1 : 0 ≤ 1 + u := by linarith [(abs_le.1 hu).1]
    have hu2 : 0 ≤ 1 - u := by linarith [(abs_le.1 hu).2]
    have hexp1 : 0 < Real.exp t := Real.exp_pos t
    have hexp2 : 0 < Real.exp (-t) := Real.exp_pos (-t)
    by_cases h0 : 1 + u = 0
    · have : 1 - u = 2 := by linarith
      rw [h0, this]; positivity
    · have : 0 < 1 + u := lt_of_le_of_ne hu1 (Ne.symm h0)
      have h1 : 0 < (1 + u) * Real.exp t := mul_pos this hexp1
      have h2 : 0 ≤ (1 - u) * Real.exp (-t) := mul_nonneg hu2 hexp2.le
      linarith
  let g : ℝ → ℝ := fun t => u * t + t ^ 2 / 2 - Real.log (Real.cosh t + u * Real.sinh t)
  let g' : ℝ → ℝ :=
      fun t => u + t - (Real.sinh t + u * Real.cosh t) / (Real.cosh t + u * Real.sinh t)
  have hdg : ∀ t : ℝ, HasDerivAt g (g' t) t := by
    intro t
    have h1 : HasDerivAt (fun t => u * t + t ^ 2 / 2) (u + t) t := by
      have ha : HasDerivAt (fun t => u * t) u t := by
        simpa using (hasDerivAt_id t).const_mul u
      have hb : HasDerivAt (fun t => t ^ 2 / 2) t t := by
        have := (hasDerivAt_pow 2 t).div_const (2 : ℝ)
        convert this using 1; ring
      exact ha.add hb
    have h2 : HasDerivAt (fun t => Real.cosh t + u * Real.sinh t)
        (Real.sinh t + u * Real.cosh t) t :=
      (Real.hasDerivAt_cosh t).add ((Real.hasDerivAt_sinh t).const_mul u)
    have h3 : HasDerivAt (fun t => Real.log (Real.cosh t + u * Real.sinh t))
        ((Real.sinh t + u * Real.cosh t) / (Real.cosh t + u * Real.sinh t)) t :=
      h2.log (hpos t).ne'
    exact h1.sub h3
  have hdg' : ∀ t : ℝ, HasDerivAt g'
      (1 - (1 - u ^ 2) / (Real.cosh t + u * Real.sinh t) ^ 2) t := by
    intro t
    have h1 : HasDerivAt (fun t => u + t) 1 t := by
      have hadd := (hasDerivAt_const t u).add (hasDerivAt_id t)
      have hfun : ((fun _ : ℝ => u) + id) = fun t : ℝ => u + t := rfl
      rw [hfun, zero_add] at hadd
      exact hadd
    have hnum : HasDerivAt (fun t => Real.sinh t + u * Real.cosh t)
        (Real.cosh t + u * Real.sinh t) t :=
      (Real.hasDerivAt_sinh t).add ((Real.hasDerivAt_cosh t).const_mul u)
    have hden : HasDerivAt (fun t => Real.cosh t + u * Real.sinh t)
        (Real.sinh t + u * Real.cosh t) t :=
      (Real.hasDerivAt_cosh t).add ((Real.hasDerivAt_sinh t).const_mul u)
    have hq := hnum.div hden (hpos t).ne'
    have hnum_eq :
        (Real.cosh t + u * Real.sinh t) * (Real.cosh t + u * Real.sinh t) -
        (Real.sinh t + u * Real.cosh t) * (Real.sinh t + u * Real.cosh t) = 1 - u ^ 2 := by
      have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
      nlinarith
    have hq' : HasDerivAt (fun t => (Real.sinh t + u * Real.cosh t) /
        (Real.cosh t + u * Real.sinh t))
        ((1 - u ^ 2) / (Real.cosh t + u * Real.sinh t) ^ 2) t := by
      convert hq using 1
      rw [hnum_eq]
    exact h1.sub hq'
  have hg'_mono : Monotone g' := by
    refine monotone_of_deriv_nonneg (fun t => (hdg' t).differentiableAt) fun t => ?_
    rw [(hdg' t).deriv]
    have hden_pos : 0 < (Real.cosh t + u * Real.sinh t) ^ 2 := sq_pos_of_pos (hpos t)
    rw [sub_nonneg, div_le_one hden_pos]
    set A := (1 + u) * Real.exp t
    set B := (1 - u) * Real.exp (-t)
    have hcs : Real.cosh t + u * Real.sinh t = (A + B) / 2 := by
      simp only [A, B, Real.cosh_eq, Real.sinh_eq]; ring
    have hab : 1 - u ^ 2 = A * B := by
      simp only [A, B]
      have hexp : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
      calc
        1 - u ^ 2 = (1 + u) * (1 - u) * 1 := by ring
        _ = (1 + u) * (1 - u) * (Real.exp t * Real.exp (-t)) := by rw [hexp]
        _ = ((1 + u) * Real.exp t) * ((1 - u) * Real.exp (-t)) := by ring
    rw [hcs, hab]
    nlinarith [sq_nonneg (A - B)]
  have hg'_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ g' t := by
    intro t ht
    have h0 : g' 0 = 0 := by simp [g']
    rw [← h0]
    exact hg'_mono ht
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ => (hdg t).continuousAt.continuousWithinAt)
      (fun t _ => (hdg t).differentiableAt.differentiableWithinAt)
      fun t ht => ?_
    rw [(hdg t).deriv]
    exact hg'_nonneg t (le_of_lt (by simpa using ht))
  have hg0 : g 0 = 0 := by simp [g]
  have hge := hg_mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hα) hα
  rw [hg0] at hge
  simp only [g] at hge
  linarith

/-- **Corollary (Quadratic One-Step Potential Bound, preserving the `b δ` term).** -/
theorem smoothPot_step_quad {m : ℕ} (L : ℕ) (hm : L + 1 ≤ m) {β : ℝ} (hβ : 0 < β)
    (x : Fin m → ℝ) (b : Bool) :
    let s := peelingSign L hm β x
    let δ := peelingDelta L hm β x
    smoothPot L β (fun i => x i + signVal b * signVal (s i)) - smoothPot L β x ≤
      signVal b * δ + (totalWeight L : ℝ) / (2 * β) := by
  set δ := peelingDelta L hm β x
  have hWpos : (0 : ℝ) < (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
  have h1 := smoothPot_step_exact L hm hβ x b
  have hu : |signVal b * δ / (totalWeight L : ℝ)| ≤ 1 := by
    rw [abs_div, abs_mul, abs_signVal, one_mul, abs_of_pos hWpos, div_le_one hWpos]
    have hδ := abs_peelingDelta_le_one L hm hβ x
    have hW1 : (1 : ℝ) ≤ (totalWeight L : ℝ) := by exact_mod_cast totalWeight_pos L
    linarith
  have h2 := log_cosh_add_mul_sinh_le (α := 1 / β) (by positivity) hu
  have hmul := mul_le_mul_of_nonneg_left h2 (mul_nonneg hWpos.le hβ.le)
  have hsimp :
      (totalWeight L : ℝ) * β *
        (signVal b * δ / (totalWeight L : ℝ) * (1 / β) + (1 / β) ^ 2 / 2) =
      signVal b * δ + (totalWeight L : ℝ) / (2 * β) := by
    field_simp [hWpos.ne', hβ.ne']
  linarith

end FeedbackListDecoding
