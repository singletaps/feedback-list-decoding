module

public import FeedbackListDecoding.Potential
public import FeedbackListDecoding.CapacityConverse

/-!
# Hybrid Entropy–Quadratic Potential for General List Size `L ≥ 1` (Sections 3–4 of G4L-CAPACITY)

The regularizer acts on mass $W=2^{L+1}-1$ with weights $2^k$ for $0\le k\le L$.

* `conjK_step_split` separates heavy and light coordinates (Lemma 5).
* `listHybridPot_zero_le` and `dyadicOrderPotH_le_listHybridPot` give the two endpoint
  bounds (Lemma 3). Lean index `L` represents the $(L+1)$-st largest score.
* `minimizer_dyadic_structure` identifies the weights of the first strict ranks (Lemma 4).
* `listHybridPot_step` constructs a single sign vector that works for both responses
  (Lemma 6). The increase is at most
  $\max(1,W\ln(\cosh\lambda)/\lambda)+2W/(A\eta)+K_\lambda\eta$.
-/

@[expose] public section

namespace FeedbackListDecoding

open scoped BigOperators

/-! ### 1. Scaled Simplex `P = { p ≥ 0 : ∑ p_i = W }` and Fenchel Conjugate `K(u)` -/

/-- Scaled probability simplex of total mass `W = totalWeight L = 2^(L+1) - 1`. -/
def wSimplex (L m : ℕ) : Set (Fin m → ℝ) :=
  { p | (∀ i, 0 ≤ p i) ∧ ∑ i : Fin m, p i = (totalWeight L : ℝ) }

lemma wSimplex_nonempty (L : ℕ) {m : ℕ} (hm : 0 < m) : (wSimplex L m).Nonempty := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  refine ⟨fun _ => (totalWeight L : ℝ) / (m : ℝ), ?_, ?_⟩
  · intro _; positivity
  · simp; field_simp

lemma continuous_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma continuousOn_finset_sum_local {α ι : Type*} [TopologicalSpace α]
    {S : Set α} (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, ContinuousOn (f i) S) :
    ContinuousOn (fun x => ∑ i ∈ s, f i x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma isCompact_wSimplex (L m : ℕ) : IsCompact (wSimplex L m) := by
  have hsub : wSimplex L m ⊆
      Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) (totalWeight L : ℝ)) := by
    intro p hp i _
    refine ⟨hp.1 i, ?_⟩
    calc p i ≤ ∑ j : Fin m, p j := Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
      _ = (totalWeight L : ℝ) := hp.2
  have hclosed : IsClosed (wSimplex L m) := by
    have h1 : IsClosed { p : Fin m → ℝ | ∀ i, 0 ≤ p i } := by
      have : { p : Fin m → ℝ | ∀ i, 0 ≤ p i } = ⋂ i : Fin m, { p : Fin m → ℝ | 0 ≤ p i } := by
        ext p; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { p : Fin m → ℝ | ∑ i : Fin m, p i = (totalWeight L : ℝ) } :=
      isClosed_eq (continuous_finset_sum_local Finset.univ _
          fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub

/-- Hybrid regularizer `J(p) = λ⁻¹ ∑ p_i ln(p_i / W) + (A/2) ∑ p_i²` (Eq. (5)). -/
noncomputable def regJ (L : ℕ) {m : ℕ} (lam A : ℝ) (p : Fin m → ℝ) : ℝ :=
  lam⁻¹ * (∑ i : Fin m, p i * Real.log (p i / (totalWeight L : ℝ))) +
  (A / 2) * (∑ i : Fin m, (p i) ^ 2)

/-- Objective inside Fenchel conjugate `K(u)`. -/
noncomputable def conjObj (L : ℕ) {m : ℕ} (lam A : ℝ) (u p : Fin m → ℝ) : ℝ :=
  (∑ i : Fin m, p i * u i) - regJ L lam A p

/-- Fenchel conjugate `K(u) = max_{p ∈ P} (p · u - J(p))` (Eq. (5)). -/
noncomputable def conjK (L : ℕ) {m : ℕ} (lam A : ℝ) (u : Fin m → ℝ) : ℝ :=
  sSup (conjObj L lam A u '' wSimplex L m)

/-- Equivalent form of `regJ` on `wSimplex L m` separating out `-W ln W`. -/
lemma regJ_eq_split {L m : ℕ} (lam A : ℝ) {p : Fin m → ℝ} (hp : p ∈ wSimplex L m) :
    regJ L lam A p =
      lam⁻¹ * ((∑ i : Fin m, p i * Real.log (p i)) -
        (totalWeight L : ℝ) * Real.log (totalWeight L : ℝ)) +
      (A / 2) * (∑ i : Fin m, (p i) ^ 2) := by
  have hW_pos : (0 : ℝ) < (totalWeight L : ℝ) := Nat.cast_pos.2 (totalWeight_pos L)
  unfold regJ
  congr 2
  have hterm : ∀ i : Fin m,
      p i * Real.log (p i / (totalWeight L : ℝ)) =
      p i * Real.log (p i) - p i * Real.log (totalWeight L : ℝ) := by
    intro i
    rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
    · rw [← h0]; simp
    · rw [Real.log_div (ne_of_gt hpos) (ne_of_gt hW_pos)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2]

lemma continuousOn_conjObj (L : ℕ) {m : ℕ} (lam A : ℝ) (u : Fin m → ℝ) :
    ContinuousOn (conjObj L lam A u) (wSimplex L m) := by
  have hW_pos : (0 : ℝ) < (totalWeight L : ℝ) := Nat.cast_pos.2 (totalWeight_pos L)
  have hcongr : Set.EqOn (conjObj L lam A u)
      (fun p => (∑ i : Fin m, p i * u i) -
        (lam⁻¹ * ((∑ i : Fin m, p i * Real.log (p i)) -
          (totalWeight L : ℝ) * Real.log (totalWeight L : ℝ)) +
         (A / 2) * (∑ i : Fin m, (p i) ^ 2)))
      (wSimplex L m) := fun p hp => by unfold conjObj; rw [regJ_eq_split lam A hp]
  refine ContinuousOn.congr ?_ hcongr
  have hlin : ContinuousOn (fun p : Fin m → ℝ => ∑ i : Fin m, p i * u i) (wSimplex L m) :=
    (continuous_finset_sum_local Finset.univ _ fun i _ =>
        (continuous_apply i).mul continuous_const).continuousOn
  have hent : ContinuousOn (fun p : Fin m → ℝ => ∑ i : Fin m, p i *
      Real.log (p i)) (wSimplex L m) :=
    continuousOn_finset_sum_local Finset.univ _ fun i _ =>
      continuousOn_mul_log_nonneg.comp (continuous_apply i).continuousOn (fun p hp => hp.1 i)
  have hsq : ContinuousOn (fun p : Fin m → ℝ => ∑ i : Fin m, (p i) ^ 2) (wSimplex L m) :=
    (continuous_finset_sum_local Finset.univ _ fun i _ => (continuous_apply i).pow 2).continuousOn
  exact hlin.sub ((continuousOn_const.mul (hent.sub continuousOn_const)).add
      (continuousOn_const.mul hsq))

lemma exists_maximizer_conjK (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u : Fin m → ℝ) :
    ∃ p ∈ wSimplex L m, conjObj L lam A u p = conjK L lam A u ∧
      ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p := by
  obtain ⟨p, hp_mem, hp_max⟩ :=
    (isCompact_wSimplex L m).exists_isMaxOn (wSimplex_nonempty L hm)
        (continuousOn_conjObj L lam A u)
  have hmax_all : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p :=
      fun q hq => hp_max hq
  have heq : conjObj L lam A u p = conjK L lam A u := by
    unfold conjK
    refine le_antisymm ?_ ?_
    · refine le_csSup ⟨conjObj L lam A u p, ?_⟩ ⟨p, hp_mem, rfl⟩
      rintro y ⟨q, hq, rfl⟩; exact hmax_all q hq
    · refine csSup_le ⟨conjObj L lam A u p, p, hp_mem, rfl⟩ ?_
      rintro y ⟨q, hq, rfl⟩; exact hmax_all q hq
  exact ⟨p, hp_mem, heq, hmax_all⟩

lemma conjObj_le_conjK (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u : Fin m → ℝ)
    {q : Fin m → ℝ} (hq : q ∈ wSimplex L m) :
    conjObj L lam A u q ≤ conjK L lam A u := by
  obtain ⟨p, _, hp_eq, hp_max⟩ := exists_maximizer_conjK L hm lam A u
  rw [← hp_eq]; exact hp_max q hq

lemma conjK_add_const (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A c : ℝ) (u : Fin m → ℝ) :
    conjK L lam A (fun i => u i + c) = conjK L lam A u + (totalWeight L : ℝ) * c := by
  have hobj : ∀ p ∈ wSimplex L m,
      conjObj L lam A (fun i => u i + c) p = conjObj L lam A u p + (totalWeight L : ℝ) * c := by
    intro p hp; unfold conjObj
    have hsum : (∑ i : Fin m, p i * (u i + c)) = (∑ i : Fin m, p i * u i) +
        (totalWeight L : ℝ) * c := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2]
    rw [hsum]; ring
  obtain ⟨p1, hp1, heq1, hmax1⟩ := exists_maximizer_conjK L hm lam A (fun i => u i + c)
  obtain ⟨p2, hp2, heq2, hmax2⟩ := exists_maximizer_conjK L hm lam A u
  refine le_antisymm ?_ ?_
  · rw [← heq1, hobj p1 hp1, ← heq2]; linarith [hmax2 p1 hp1]
  · rw [← heq2, ← heq1]; linarith [hmax1 p2 hp2, hobj p2 hp2]

lemma conjK_sub_le_l1 (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A : ℝ) (u u' : Fin m → ℝ) :
    conjK L lam A u' - conjK L lam A u ≤ (totalWeight L : ℝ) * ∑ i : Fin m, |u' i - u i| := by
  obtain ⟨p', hp', heq', _⟩ := exists_maximizer_conjK L hm lam A u'
  have hle := conjObj_le_conjK L hm lam A u hp'
  have hdiff : conjObj L lam A u' p' - conjObj L lam A u p' = ∑ i : Fin m, p' i * (u' i - u i) := by
    unfold conjObj
    rw [sub_sub_sub_cancel_right, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hp'_leW : ∀ i, p' i ≤ (totalWeight L : ℝ) := fun i => by
    calc p' i ≤ ∑ j : Fin m, p' j := Finset.single_le_sum (fun j _ => hp'.1 j) (Finset.mem_univ i)
      _ = (totalWeight L : ℝ) := hp'.2
  calc conjK L lam A u' - conjK L lam A u
      ≤ conjObj L lam A u' p' - conjObj L lam A u p' := by linarith
    _ = ∑ i : Fin m, p' i * (u' i - u i) := hdiff
    _ ≤ ∑ i : Fin m, (totalWeight L : ℝ) * |u' i - u i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc p' i * (u' i - u i) ≤ p' i * |u' i - u i| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hp'.1 i)
          _ ≤ (totalWeight L : ℝ) * |u' i - u i| :=
              mul_le_mul_of_nonneg_right (hp'_leW i) (abs_nonneg _)
    _ = (totalWeight L : ℝ) * ∑ i : Fin m, |u' i - u i| := (Finset.mul_sum _ _ _).symm

lemma continuous_conjK (L : ℕ) {m : ℕ} (hm : 0 < m) (lam A : ℝ) :
    Continuous (conjK L (m := m) lam A) := by
  have hW_pos : (0 : ℝ) < (totalWeight L : ℝ) := Nat.cast_pos.2 (totalWeight_pos L)
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε / ((totalWeight L : ℝ) * (m : ℝ)), by positivity, fun u' hu' => ?_⟩
  rw [Real.dist_eq]
  have hdist_i : ∀ i : Fin m, |u' i - u i| < ε / ((totalWeight L : ℝ) * (m : ℝ)) := fun i => by
    have hle := dist_le_pi_dist u' u i
    rw [Real.dist_eq] at hle
    exact lt_of_le_of_lt hle hu'
  have hsum_lt : (totalWeight L : ℝ) * ∑ i : Fin m, |u' i - u i| < ε := by
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩)
      (fun i _ => hdist_i i)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have hmul := mul_lt_mul_of_pos_left hlt hW_pos
    have hcancel : (totalWeight L : ℝ) * ((m : ℝ) * (ε / ((totalWeight L : ℝ) * (m : ℝ)))) = ε := by
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      field_simp [ne_of_gt hW_pos, hm_ne]
    linarith
  have h1 := conjK_sub_le_l1 L hm lam A u u'
  have h2 := conjK_sub_le_l1 L hm lam A u' u
  have hsymm : ∑ i : Fin m, |u i - u' i| = ∑ i : Fin m, |u' i - u i| :=
    Finset.sum_congr rfl fun i _ => abs_sub_comm (u i) (u' i)
  rw [hsymm] at h2
  rw [abs_lt]; constructor <;> linarith

/-! ### 2. Interiority, 1D KKT, Bregman Identity, `(1/A)`-Smoothness, and Step-2 Split -/

def perturb2 {m : ℕ} (p : Fin m → ℝ) (i j : Fin m) (t : ℝ) : Fin m → ℝ :=
  Function.update (Function.update p i (p i + t)) j (p j - t)

lemma perturb2_mem_wSimplex {L m : ℕ} {p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    {i j : Fin m} (hij : i ≠ j) {t : ℝ} (ht1 : -p i ≤ t) (ht2 : t ≤ p j) :
    perturb2 p i j t ∈ wSimplex L m := by
  constructor
  · intro k; unfold perturb2
    by_cases hkj : k = j
    · subst hkj; simp; linarith
    · rw [Function.update_of_ne hkj]
      by_cases hki : k = i
      · subst hki; simp; linarith
      · rw [Function.update_of_ne hki]; exact hp.1 k
  · unfold perturb2
    have hsum_diff : (∑ k : Fin m, Function.update (Function.update p i (p i + t)) j (p j - t) k) -
        (∑ k : Fin m, p k) = 0 := by
      rw [← Finset.sum_sub_distrib]
      have hzero : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ∉ ({i, j} : Finset (Fin m)) →
          Function.update (Function.update p i (p i + t)) j (p j - t) k - p k = 0 := by
        intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [Function.update_of_ne hk.2, Function.update_of_ne hk.1]
      rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hzero, Finset.sum_pair hij]
      simp [Function.update_of_ne hij]
    linarith [hsum_diff, hp.2]

lemma conjObj_perturb2_sub {L m : ℕ} (lam A : ℝ) (u : Fin m → ℝ) {p : Fin m → ℝ}
    (hp : p ∈ wSimplex L m) {i j : Fin m} (hij : i ≠ j) {t : ℝ}
    (ht1 : -p i ≤ t) (ht2 : t ≤ p j) :
    conjObj L lam A u (perturb2 p i j t) - conjObj L lam A u p =
      t * (u i - u j)
      - lam⁻¹ * (((p i + t) * Real.log (p i + t) - p i * Real.log (p i)) +
                 ((p j - t) * Real.log (p j - t) - p j * Real.log (p j)))
      - (A / 2) * (2 * t ^ 2 + 2 * t * (p i - p j)) := by
  have hp' : perturb2 p i j t ∈ wSimplex L m := perturb2_mem_wSimplex hp hij ht1 ht2
  have hsum_diff : ∀ (f : Fin m → ℝ → ℝ),
      (∑ k : Fin m, f k (perturb2 p i j t k)) - (∑ k : Fin m, f k (p k)) =
      (f i (p i + t) - f i (p i)) + (f j (p j - t) - f j (p j)) := by
    intro f
    rw [← Finset.sum_sub_distrib]
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin m)), k ∉ ({i, j} : Finset (Fin m)) →
        f k (perturb2 p i j t k) - f k (p k) = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [perturb2, Function.update_of_ne hk.2, Function.update_of_ne hk.1]
    rw [← Finset.sum_subset (Finset.subset_univ {i, j}) hzero, Finset.sum_pair hij]
    simp [perturb2, Function.update_of_ne hij]
  unfold conjObj
  rw [regJ_eq_split lam A hp', regJ_eq_split lam A hp]
  have h1 := hsum_diff (fun k x => x * u k)
  have h2 := hsum_diff (fun k x => x * Real.log x)
  have h3 := hsum_diff (fun _ x => x ^ 2)
  have h1' : (p i + t) * u i - p i * u i + ((p j - t) * u j - p j * u j) = t * (u i - u j) := by
    ring
  have h3' : (p i + t) ^ 2 - (p i) ^ 2 + ((p j - t) ^ 2 - (p j) ^ 2) = 2 *
      t ^ 2 + 2 * t * (p i - p j) := by ring
  have h2m := congrArg (fun x => lam⁻¹ * x) h2
  have h3m := congrArg (fun x => (A / 2) * x) (h3.trans h3')
  linarith [h1, h1', h2m, h3m]

lemma maximizer_pos {L m : ℕ} {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    (hmax : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p) :
    ∀ i : Fin m, 0 < p i := by
  intro i
  by_contra hle; push Not at hle
  have hpi0 : p i = 0 := le_antisymm hle (hp.1 i)
  have hW_pos : (0 : ℝ) < (totalWeight L : ℝ) := Nat.cast_pos.2 (totalWeight_pos L)
  have hex_j : ∃ j : Fin m, 0 < p j := by
    by_contra hall; push Not at hall
    have hsum0 : ∑ k : Fin m, p k ≤ 0 := Finset.sum_nonpos fun k _ => hall k
    linarith [hp.2]
  obtain ⟨j, hpj⟩ := hex_j
  have hij : i ≠ j := fun h => by subst h; linarith
  let C : ℝ := u j - u i - lam⁻¹ * Real.log (p j) + A * p j
  let h : ℝ := min (p j / 2) (Real.exp (-(lam * (max C 0 + 1))))
  have hh_pos : 0 < h := lt_min (half_pos hpj) (Real.exp_pos _)
  have hh_le_pj : h ≤ p j := le_trans (min_le_left _ _) (by linarith)
  have hmem : perturb2 p i j h ∈ wSimplex L m :=
    perturb2_mem_wSimplex hp hij (by linarith) hh_le_pj
  have hdiff := conjObj_perturb2_sub lam A u hp hij (by linarith) hh_le_pj
  have hle0 : conjObj L lam A u (perturb2 p i j h) - conjObj L lam A u p ≤ 0 :=
    sub_nonpos.2 (hmax _ hmem)
  have hpjh_pos : 0 < p j - h := by
    linarith [min_le_left (p j / 2) (Real.exp (-(lam * (max C 0 + 1))))]
  have hlog_mono : Real.log (p j - h) ≤ Real.log (p j) := Real.log_le_log hpjh_pos (by linarith)
  have hj_ent : (p j - h) * Real.log (p j - h) - p j * Real.log (p j) ≤ -h * Real.log (p j) := by
    have := mul_le_mul_of_nonneg_left hlog_mono (le_of_lt hpjh_pos); linarith
  have hlog_h : Real.log h ≤ -(lam * (max C 0 + 1)) := by
    calc Real.log h ≤ Real.log (Real.exp (-(lam * (max C 0 + 1)))) :=
          Real.log_le_log hh_pos (min_le_right _ _)
      _ = -(lam * (max C 0 + 1)) := Real.log_exp _
  have hinv_lam : 0 < lam⁻¹ := inv_pos.2 hlam
  have h1 : lam⁻¹ * (h * Real.log h) ≤ -(h * (max C 0 + 1)) := by
    have := mul_le_mul_of_nonneg_left hlog_h (le_of_lt (mul_pos hinv_lam hh_pos))
    have hcancel : lam⁻¹ * h * -(lam * (max C 0 + 1)) = -(h * (max C 0 + 1)) := by
      field_simp [ne_of_gt hlam]
    linarith
  have hquad : (A / 2) * (2 * h ^ 2 + 2 * h * (0 - p j)) ≤ h * (A * p j) := by
    nlinarith [mul_le_mul_of_nonneg_left hh_le_pj (le_of_lt hh_pos)]
  have hge_C : C ≤ max C 0 := le_max_left C 0
  rw [hpi0, zero_add, zero_mul, sub_zero] at hdiff
  have hent_bound : lam⁻¹ * (h * Real.log h + ((p j - h) * Real.log (p j -
      h) - p j * Real.log (p j))) ≤
      -(h * (max C 0 + 1)) - h * (lam⁻¹ * Real.log (p j)) := by
    have := mul_le_mul_of_nonneg_left hj_ent (le_of_lt hinv_lam); linarith
  have hC_def : C = u j - u i - lam⁻¹ * Real.log (p j) + A * p j := rfl
  nlinarith

lemma maximizer_kkt {L m : ℕ} {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    (hmax : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p) :
    ∀ i j : Fin m,
      u i - lam⁻¹ * (Real.log (p i) + 1) - A * p i =
      u j - lam⁻¹ * (Real.log (p j) + 1) - A * p j := by
  intro i j
  by_cases hij : i = j
  · subst hij; rfl
  have hpi : 0 < p i := maximizer_pos hlam hA hp hmax i
  have hpj : 0 < p j := maximizer_pos hlam hA hp hmax j
  let φ : ℝ → ℝ := fun t =>
    t * (u i - u j)
    - lam⁻¹ * (((p i + t) * Real.log (p i + t) - p i * Real.log (p i)) +
               ((p j - t) * Real.log (p j - t) - p j * Real.log (p j)))
    - (A / 2) * (2 * t ^ 2 + 2 * t * (p i - p j))
  have hloc : IsLocalMax φ 0 := by
    rw [IsLocalMax, IsMaxFilter, Filter.Eventually, Metric.mem_nhds_iff]
    refine ⟨min (p i) (p j), lt_min hpi hpj, fun t ht => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    have ht1 : -p i ≤ t := by linarith [min_le_left (p i) (p j)]
    have ht2 : t ≤ p j := by linarith [min_le_right (p i) (p j)]
    have hmem := perturb2_mem_wSimplex hp hij ht1 ht2
    have hle : conjObj L lam A u (perturb2 p i j t) - conjObj L lam A u p ≤ 0 :=
      sub_nonpos.2 (hmax _ hmem)
    have hphi0 : φ 0 = 0 := by simp [φ]
    change φ t ≤ φ 0
    rw [hphi0, show φ t = conjObj L lam A u (perturb2 p i j t) - conjObj L lam A u p from
      (conjObj_perturb2_sub lam A u hp hij ht1 ht2).symm]
    exact hle
  have hd_add : HasDerivAt (fun t : ℝ => p i + t) 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (p i)).fun_add (hasDerivAt_id' 0)
  have hd_sub : HasDerivAt (fun t : ℝ => p j - t) (-1) 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) (p j)).fun_sub (hasDerivAt_id' 0)
  have hd_ent_i : HasDerivAt (fun t : ℝ => (p i + t) * Real.log (p i + t) - p i * Real.log (p i))
      (1 * Real.log (p i) + p i * ((p i)⁻¹ * 1)) 0 := by
    have hlog := (Real.hasDerivAt_log (by simpa using ne_of_gt hpi)).comp 0 hd_add
    simpa using (hd_add.fun_mul hlog).sub_const (p i * Real.log (p i))
  have hd_ent_j : HasDerivAt (fun t : ℝ => (p j - t) * Real.log (p j - t) - p j * Real.log (p j))
      ((-1) * Real.log (p j) + p j * ((p j)⁻¹ * (-1))) 0 := by
    have hlog := (Real.hasDerivAt_log (by simpa using ne_of_gt hpj)).comp 0 hd_sub
    simpa using (hd_sub.fun_mul hlog).sub_const (p j * Real.log (p j))
  have hd_lin : HasDerivAt (fun t : ℝ => t * (u i - u j)) (u i - u j) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (u i - u j)
  have hd_quad : HasDerivAt (fun t : ℝ => (A / 2) * (2 * t ^ 2 + 2 * t * (p i - p j)))
      ((A / 2) * (2 * (2 * 0) + 2 * (p i - p j))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (2 * (2 * (0 : ℝ))) 0 := by
      simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2)
    have h2 : HasDerivAt (fun t : ℝ => 2 * t * (p i - p j)) (2 * (p i - p j)) 0 := by
      have hrew : (fun t : ℝ => 2 * t * (p i - p j)) = fun t => t * (2 * (p i - p j)) := by
        ext t
        ring
      rw [hrew]; simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (2 * (p i - p j))
    exact (h1.fun_add h2).const_mul (A / 2)
  have hd_phi : HasDerivAt φ
      ((u i - u j) - lam⁻¹ * ((1 * Real.log (p i) + p i * ((p i)⁻¹ * 1)) +
        ((-1) * Real.log (p j) + p j * ((p j)⁻¹ * (-1)))) -
        (A / 2) * (2 * (2 * 0) + 2 * (p i - p j))) 0 :=
    (hd_lin.fun_sub ((hd_ent_i.fun_add hd_ent_j).const_mul lam⁻¹)).fun_sub hd_quad
  have hzero : _ = (0 : ℝ) := hloc.hasDerivAt_eq_zero hd_phi
  have hi_inv : p i * ((p i)⁻¹ * 1) = 1 := by field_simp [ne_of_gt hpi]
  have hj_inv : p j * ((p j)⁻¹ * (-1)) = -1 := by field_simp [ne_of_gt hpj]
  rw [hi_inv, hj_inv] at hzero
  linarith

noncomputable def klScalar (a b : ℝ) : ℝ :=
  a * Real.log (a / b) - a + b

lemma klScalar_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ klScalar a b := by
  unfold klScalar
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp; linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have hlog : Real.log (b / a) = -Real.log (a / b) := by rw [← Real.log_inv, inv_div]
    rw [hlog] at h
    have hmul := mul_le_mul_of_nonneg_left h (le_of_lt ha_pos)
    have hcancel : a * (b / a - 1) = b - a := by field_simp [ne_of_gt ha_pos]
    linarith

lemma fenchel_klScalar {lam a b r : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) (hb : 0 < b) :
    a * r - lam⁻¹ * klScalar a b ≤ (b / lam) * (Real.exp (lam * r) - 1) := by
  let b' := b * Real.exp (lam * r)
  have hb' : 0 < b' := mul_pos hb (Real.exp_pos _)
  have hkl := klScalar_nonneg ha hb'
  have hid : klScalar a b' = klScalar a b - lam * (a * r) + b * (Real.exp (lam * r) - 1) := by
    unfold klScalar
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · dsimp [b']; simp; ring
    · dsimp [b']
      rw [Real.log_div (ne_of_gt ha_pos) (ne_of_gt (mul_pos hb (Real.exp_pos _))),
          Real.log_mul (ne_of_gt hb) (ne_of_gt (Real.exp_pos _)),
          Real.log_exp, Real.log_div (ne_of_gt ha_pos) (ne_of_gt hb)]
      ring
  rw [hid] at hkl
  have hmul := mul_le_mul_of_nonneg_left hkl (le_of_lt (inv_pos.2 hlam))
  have hrew : lam⁻¹ * (klScalar a b - lam * (a * r) + b * (Real.exp (lam * r) - 1)) =
      lam⁻¹ * klScalar a b - a * r + (b / lam) * (Real.exp (lam * r) - 1) := by
    field_simp [ne_of_gt hlam]
  linarith

/-- Exact Bregman identity (Equation (10) of G4L-CAPACITY). -/
lemma bregman_conjObj_eq {L m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    (hmax : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p)
    {q : Fin m → ℝ} (hq : q ∈ wSimplex L m) (v : Fin m → ℝ) :
    conjObj L lam A (fun i => u i + v i) q - conjObj L lam A u p =
      (∑ i : Fin m, q i * v i)
      - lam⁻¹ * (∑ i : Fin m, klScalar (q i) (p i))
      - (A / 2) * (∑ i : Fin m, (q i - p i) ^ 2) := by
  have hpi_pos : ∀ i, 0 < p i := maximizer_pos hlam hA hp hmax
  let i0 : Fin m := ⟨0, hm⟩
  let c : ℝ := u i0 - lam⁻¹ * (Real.log (p i0) + 1) - A * p i0
  have hkkt : ∀ i : Fin m, u i = c + lam⁻¹ * (Real.log (p i) + 1) + A * p i := by
    intro i
    have h := maximizer_kkt hlam hA hp hmax i i0
    dsimp [c]; linarith
  have hdiff_u : (∑ i : Fin m, q i * u i) - (∑ i : Fin m, p i * u i) =
      lam⁻¹ * (∑ i : Fin m, (q i - p i) * (Real.log (p i) + 1)) +
      A * (∑ i : Fin m, (q i - p i) * p i) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin m, q i * u i - p i * u i =
        c * (q i - p i) + (lam⁻¹ * ((q i - p i) * (Real.log (p i) + 1)) +
            A * ((q i - p i) * p i)) := by
      intro i; rw [hkkt i]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hzero : ∑ i : Fin m, (q i - p i) = 0 := by
      rw [Finset.sum_sub_distrib, hq.2, hp.2, sub_self]
    rw [hzero, mul_zero, zero_add]
  have hterm_ent : ∀ i : Fin m,
      (q i * Real.log (q i) - p i * Real.log (p i)) - (q i - p i) * (Real.log (p i) + 1) =
      klScalar (q i) (p i) := by
    intro i; unfold klScalar
    rcases eq_or_lt_of_le (hq.1 i) with h0 | hpos
    · rw [← h0]; simp; ring
    · rw [Real.log_div (ne_of_gt hpos) (ne_of_gt (hpi_pos i))]; ring
  have hsum_ent : (∑ i : Fin m, q i * Real.log (q i)) - (∑ i : Fin m, p i * Real.log (p i)) -
      (∑ i : Fin m, (q i - p i) * (Real.log (p i) + 1)) = ∑ i : Fin m, klScalar (q i) (p i) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm_ent i
  have hsum_sq : (∑ i : Fin m, (q i) ^ 2) - (∑ i : Fin m, (p i) ^ 2) -
      2 * (∑ i : Fin m, (q i - p i) * p i) = ∑ i : Fin m, (q i - p i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hsplit_v : ∑ i : Fin m, q i * (u i + v i) = (∑ i : Fin m, q i *
      u i) + ∑ i : Fin m, q i * v i := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have h2 := congrArg (fun x => lam⁻¹ * x) hsum_ent
  have h3 := congrArg (fun x => (A / 2) * x) hsum_sq
  unfold conjObj
  rw [regJ_eq_split lam A hq, regJ_eq_split lam A hp, hsplit_v]
  linarith [hdiff_u, h2, h3]

/-- **`(1/A)`-Smoothness of `conjK`:** `K(u + v) - K(u) ≤ p · v + (1/(2A)) ∑ v_i²`. -/
lemma conjK_smooth {L m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    {u p : Fin m → ℝ} (hp : p ∈ wSimplex L m)
    (heq : conjObj L lam A u p = conjK L lam A u)
    (hmax : ∀ q ∈ wSimplex L m, conjObj L lam A u q ≤ conjObj L lam A u p)
    (v : Fin m → ℝ) :
    conjK L lam A (fun i => u i + v i) - conjK L lam A u ≤
      (∑ i : Fin m, p i * v i) + (1 / (2 * A)) * ∑ i : Fin m, (v i) ^ 2 := by
  obtain ⟨q, hq, hq_eq, _⟩ := exists_maximizer_conjK L hm lam A (fun i => u i + v i)
  rw [← hq_eq, ← heq, bregman_conjObj_eq hm hlam hA hp hmax hq v]
  have hpi_pos : ∀ i, 0 < p i := maximizer_pos hlam hA hp hmax
  have hkl_nn : 0 ≤ lam⁻¹ * ∑ i : Fin m, klScalar (q i) (p i) :=
    mul_nonneg (le_of_lt (inv_pos.2 hlam))
      (Finset.sum_nonneg fun i _ => klScalar_nonneg (hq.1 i) (hpi_pos i))
  have hquad : (∑ i : Fin m, q i * v i) - (A / 2) * (∑ i : Fin m, (q i - p i) ^ 2) ≤
      (∑ i : Fin m, p i * v i) + (1 / (2 * A)) * ∑ i : Fin m, (v i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ (A * (q i - p i) - v i) ^ 2 / (2 * A) := by positivity
    have hid : (p i * v i + 1 / (2 * A) * (v i) ^ 2) - (q i * v i - A / 2 * (q i - p i) ^ 2) =
        (A * (q i - p i) - v i) ^ 2 / (2 * A) := by
      field_simp [ne_of_gt hA]; ring
    linarith
  linarith

/-- **Lemma 5 (Split single-step bound, Eq. (9) of G4L-CAPACITY).** -/
lemma conjK_step_split {L m : ℕ} (hm : 0 < m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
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
      (2 * (H.card : ℝ)) / A := by
  intro B D T z
  have hpi_pos : ∀ i, 0 < p i := maximizer_pos hlam hA hp hmax
  have hbound_h : ∀ h : ℝ, -1 ≤ h → h ≤ 1 →
      conjK L lam A (fun i => u i + b * s i) - conjK L lam A u ≤
        b * D + T * h +
        lam⁻¹ * (Real.exp (-lam * h) * (∑ i ∈ B, p i * Real.exp (lam * (b * s i))) - T) +
        (2 * (H.card : ℝ)) / A := by
    intro h hh1 hh2
    obtain ⟨q, hq, hq_eq, _⟩ := exists_maximizer_conjK L hm lam A (fun i => u i + b * s i)
    rw [← hq_eq, ← heq, bregman_conjObj_eq hm hlam hA hp hmax hq (fun i => b * s i)]
    let r : Fin m → ℝ := fun i => b * s i - h
    have hsplit_lin : ∑ i : Fin m, q i * (b * s i) = (totalWeight L : ℝ) *
        h + ∑ i : Fin m, q i * r i := by
      have : ∑ i : Fin m, q i * (b * s i) = (∑ i : Fin m, q i * h) + ∑ i : Fin m, q i * r i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by dsimp [r]; ring
      rw [this, ← Finset.sum_mul, hq.2]
    rw [hsplit_lin]
    have hpart : ∀ f : Fin m → ℝ, (∑ i : Fin m, f i) = (∑ i ∈ H, f i) + ∑ i ∈ B, f i := fun f =>
      (Finset.sum_add_sum_compl H f).symm
    rw [hpart (fun i => q i * r i), hpart (fun i => klScalar (q i) (p i)),
        hpart (fun i => (q i - p i) ^ 2)]
    have hklH : 0 ≤ lam⁻¹ * ∑ i ∈ H, klScalar (q i) (p i) :=
      mul_nonneg (le_of_lt (inv_pos.2 hlam))
        (Finset.sum_nonneg fun i _ => klScalar_nonneg (hq.1 i) (hpi_pos i))
    have hsqB : 0 ≤ (A / 2) * ∑ i ∈ B, (q i - p i) ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    have hH_bound : (∑ i ∈ H, q i * r i) - (A / 2) * (∑ i ∈ H, (q i - p i) ^ 2) ≤
        (∑ i ∈ H, p i * r i) + (2 * (H.card : ℝ)) / A := by
      have hcard_eq : (2 * (H.card : ℝ)) / A = ∑ _i ∈ H, (2 / A) := by
        simp [mul_div_assoc, mul_comm]
      rw [hcard_eq, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hr2 : (r i) ^ 2 ≤ 4 := by
        dsimp [r]
        have hbs : b * s i = 1 ∨ b * s i = -1 := by
          rcases hb with rfl | rfl <;> rcases hs i with hsi | hsi <;> simp [hsi]
        rcases hbs with h1 | h1 <;> rw [h1] <;> nlinarith
      have hcomp : q i * r i - A / 2 * (q i - p i) ^ 2 ≤ p i * r i + (r i) ^ 2 / (2 * A) := by
        have hsq : 0 ≤ (A * (q i - p i) - r i) ^ 2 / (2 * A) := by positivity
        have hid : (p i * r i + (r i) ^ 2 / (2 * A)) - (q i * r i - A / 2 * (q i - p i) ^ 2) =
            (A * (q i - p i) - r i) ^ 2 / (2 * A) := by
          field_simp [ne_of_gt hA]; ring
        linarith
      have h2A : (r i) ^ 2 / (2 * A) ≤ 2 / A := by
        rw [div_le_div_iff₀ (by positivity) hA]; nlinarith
      linarith
    have hB_bound : (∑ i ∈ B, q i * r i) - lam⁻¹ * (∑ i ∈ B, klScalar (q i) (p i)) ≤
        lam⁻¹ * (Real.exp (-lam * h) * (∑ i ∈ B, p i * Real.exp (lam * (b * s i))) - T) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hsum_le : ∑ i ∈ B, (q i * r i - lam⁻¹ * klScalar (q i) (p i)) ≤
          ∑ i ∈ B, (p i / lam) * (Real.exp (lam * r i) - 1) :=
        Finset.sum_le_sum fun i _ => fenchel_klScalar hlam (hq.1 i) (hpi_pos i)
      refine le_trans hsum_le (le_of_eq ?_)
      have hexp_split : ∀ i ∈ B,
          (p i / lam) * (Real.exp (lam * r i) - 1) =
          lam⁻¹ * (Real.exp (-lam * h) * (p i * Real.exp (lam * (b * s i))) - p i) := by
        intro i _
        have harg : Real.exp (lam * r i) = Real.exp (-lam * h) * Real.exp (lam * (b * s i)) := by
          rw [← Real.exp_add]; congr 1; dsimp [r]; ring
        rw [harg, div_eq_mul_inv]; ring
      rw [Finset.sum_congr rfl hexp_split, ← Finset.mul_sum, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
    have hH_simp : (totalWeight L : ℝ) * h + ∑ i ∈ H, p i * r i = b * D + T * h := by
      have hsum_H : ∑ i ∈ H, p i = (totalWeight L : ℝ) - T := by
        have htot := Finset.sum_add_sum_compl H p
        rw [hp.2] at htot; linarith
      have hexp : ∑ i ∈ H, p i * r i = b * D - (∑ i ∈ H, p i) * h := by
        dsimp [r, D]
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
        congr 1; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hsum_H]; ring
    linarith [hH_bound, hB_bound, hH_simp, hklH, hsqB]
  by_cases hT0 : T = 0
  · simp only [hT0, ↓reduceIte, add_zero]
    have h0 := hbound_h 0 (by norm_num) (by norm_num)
    have hB_empty : B = ∅ := by
      by_contra hne
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hne
      have hpos : 0 < T := lt_of_lt_of_le (hpi_pos i)
        (Finset.single_le_sum (fun j _ => le_of_lt (hpi_pos j)) hi)
      linarith
    simp [hT0, hB_empty] at h0
    linarith [h0]
  · simp only [hT0, ↓reduceIte]
    have hTpos : 0 < T :=
        lt_of_le_of_ne (Finset.sum_nonneg fun i _ => le_of_lt (hpi_pos i)) (Ne.symm hT0)
    have hmgf_eq : ∑ i ∈ B, p i * Real.exp (lam * (b * s i)) =
        T * (Real.cosh lam + b * (z / T) * Real.sinh lam) := by
      have hexp_pm : ∀ i ∈ B, Real.exp (lam * (b * s i)) = Real.cosh lam +
          b * s i * Real.sinh lam := by
        intro i _
        have hbs : b * s i = 1 ∨ b * s i = -1 := by
          rcases hb with rfl | rfl <;> rcases hs i with hsi | hsi <;> simp [hsi]
        rcases hbs with h1 | h1
        · rw [h1, mul_one, one_mul, Real.cosh_eq, Real.sinh_eq]; ring
        · rw [h1, mul_neg_one, neg_one_mul, Real.cosh_eq, Real.sinh_eq]; ring
      rw [Finset.sum_congr rfl fun i hi => by rw [hexp_pm i hi]]
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      have hz_eq : ∑ i ∈ B, p i * (b * s i * Real.sinh lam) = b * z * Real.sinh lam := by
        dsimp [z]; rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hz_eq]; field_simp [ne_of_gt hTpos]; ring
    have hmgf_lb : T * Real.exp (-lam) ≤ ∑ i ∈ B, p i * Real.exp (lam * (b * s i)) := by
      dsimp [T]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) (le_of_lt (hpi_pos i))
      rcases hb with rfl | rfl <;> rcases hs i with hsi | hsi <;> rw [hsi] <;> linarith
    have hmgf_ub : ∑ i ∈ B, p i * Real.exp (lam * (b * s i)) ≤ T * Real.exp lam := by
      dsimp [T]; rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 ?_) (le_of_lt (hpi_pos i))
      rcases hb with rfl | rfl <;> rcases hs i with hsi | hsi <;> rw [hsi] <;> linarith
    have harg_pos : 0 < Real.cosh lam + b * (z / T) * Real.sinh lam := by
      have : 0 < T * (Real.cosh lam + b * (z / T) * Real.sinh lam) := by
        rw [← hmgf_eq]; exact lt_of_lt_of_le (mul_pos hTpos (Real.exp_pos _)) hmgf_lb
      exact pos_of_mul_pos_right this (le_of_lt hTpos)
    let h := lam⁻¹ * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam)
    have hh1 : -1 ≤ h := by
      have h1 : Real.exp (-lam) ≤ Real.cosh lam + b * (z / T) * Real.sinh lam := by
        rw [hmgf_eq] at hmgf_lb; exact le_of_mul_le_mul_left hmgf_lb hTpos
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rw [Real.log_exp] at h2
      dsimp [h]
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos.2 hlam))
      rwa [mul_neg, inv_mul_cancel₀ (ne_of_gt hlam)] at this
    have hh2 : h ≤ 1 := by
      have h1 : Real.cosh lam + b * (z / T) * Real.sinh lam ≤ Real.exp lam := by
        rw [hmgf_eq] at hmgf_ub; exact le_of_mul_le_mul_left hmgf_ub hTpos
      have h2 := Real.log_le_log harg_pos h1; rw [Real.log_exp] at h2
      dsimp [h]
      have := mul_le_mul_of_nonneg_left h2 (le_of_lt (inv_pos.2 hlam))
      rwa [inv_mul_cancel₀ (ne_of_gt hlam)] at this
    have hkill : Real.exp (-lam * h) * (∑ i ∈ B, p i * Real.exp (lam * (b * s i))) - T = 0 := by
      rw [hmgf_eq]
      have hexp_h : Real.exp (-lam * h) = (Real.cosh lam + b * (z / T) * Real.sinh lam)⁻¹ := by
        have harg : -lam * h = -Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam) := by
          dsimp [h]; field_simp [ne_of_gt hlam]
        rw [harg, Real.exp_neg, Real.exp_log harg_pos]
      rw [hexp_h, mul_comm T, ← mul_assoc, inv_mul_cancel₀ (ne_of_gt harg_pos), one_mul, sub_self]
    have hmain := hbound_h h hh1 hh2
    rw [hkill, mul_zero, add_zero] at hmain
    have hTh : T * h = (T / lam) * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam) := by
      dsimp [h]; rw [div_eq_mul_inv]; ring
    rwa [hTh] at hmain

/-! ### 3. Descending Order Statistics, Dyadic Order Potential `F(y)`, and Hybrid Potential `G(x)`
-/

lemma sortedDesc_zero_ge {m : ℕ} (hm : 0 < m) (x : Fin m → ℝ) (i : Fin m) :
    x i ≤ sortedDesc x ⟨0, hm⟩ := by
  let k : Fin m := (descPerm x).symm i
  have hk : (⟨0, hm⟩ : Fin m) ≤ k := Nat.zero_le k.val
  simpa [sortedDesc, k] using sortedDesc_antitone x hk

lemma sortedDesc_eq_of_antitone_perm {m : ℕ} (y : Fin m → ℝ) (σ : Equiv.Perm (Fin m))
    (hanti : Antitone (fun k => y (σ k))) :
    ∀ k : Fin m, sortedDesc y k = y (σ k) := by
  intro k
  refine le_antisymm ?_ ?_
  · exact antitone_le_of_perm_le (sortedDesc_antitone y) hanti ((descPerm y).trans σ.symm)
      (fun j => by simp [sortedDesc]) k
  · exact antitone_le_of_perm_le hanti (sortedDesc_antitone y) (σ.trans (descPerm y).symm)
      (fun j => by simp [sortedDesc]) k

lemma continuous_sortedDesc {m : ℕ} (k : Fin m) : Continuous (fun y : Fin m →
    ℝ => sortedDesc y k) := by
  rw [Metric.continuous_iff]
  intro y ε hε
  refine ⟨ε, hε, fun z hz => ?_⟩
  rw [Real.dist_eq]
  let δ := dist z y
  have h1 : sortedDesc z k ≤ sortedDesc y k + δ := by
    have hadd : sortedDesc (fun i => y i + δ) k = sortedDesc y k + δ :=
      congrFun (sortedDesc_add_const y δ) k
    rw [← hadd]
    refine sortedDesc_mono (fun i => ?_) k
    have hle := dist_le_pi_dist z y i
    rw [Real.dist_eq] at hle; linarith [(abs_le.mp hle).2]
  have h2 : sortedDesc y k ≤ sortedDesc z k + δ := by
    have hadd : sortedDesc (fun i => z i + δ) k = sortedDesc z k + δ :=
      congrFun (sortedDesc_add_const z δ) k
    rw [← hadd]
    refine sortedDesc_mono (fun i => ?_) k
    have hle := dist_le_pi_dist z y i
    rw [Real.dist_eq] at hle; linarith [(abs_le.mp hle).1]
  rw [abs_lt]; constructor <;> linarith

/-- Dyadic rank weights `w_k = 2^k` for `0 ≤ k ≤ L`, and `0` for `k > L`. -/
def dyadicW (L k : ℕ) : ℝ :=
  if k ≤ L then (2 : ℝ) ^ k else 0

lemma dyadicW_nonneg (L k : ℕ) : 0 ≤ dyadicW L k := by
  unfold dyadicW; split_ifs <;> positivity

lemma sum_dyadicW_eq {L m : ℕ} (hm : L + 1 ≤ m) :
    ∑ k : Fin m, dyadicW L k.val = (totalWeight L : ℝ) := by
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k = (2 : ℝ) ^ (n + 1) - 1 := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [totalWeight_cast, ← hgeom L]
  have hfilt : ∑ k : Fin m, dyadicW L k.val =
      ∑ k ∈ Finset.univ.filter (fun k : Fin m => k.val ≤ L), (2 : ℝ) ^ k.val := by
    unfold dyadicW; rw [← Finset.sum_filter]
  rw [hfilt]
  refine Finset.sum_bij (fun k _ => k.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    have := (Finset.mem_filter.mp hk).2
    exact Finset.mem_range.mpr (by omega)
  · intro a _ b _ h; exact Fin.ext h
  · intro r hr
    have hrL : r < L + 1 := Finset.mem_range.mp hr
    exact ⟨⟨r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.lt_succ_iff.mp hrL⟩, rfl⟩

/-- Non-convex dyadic order-statistic potential `F(y) = ∑_{k=0}^L 2^k y_{[k]}`. -/
noncomputable def dyadicOrderPotH (L : ℕ) {m : ℕ} (y : Fin m → ℝ) : ℝ :=
  ∑ k : Fin m, dyadicW L k.val * sortedDesc y k

lemma dyadicOrderPotH_mono (L : ℕ) {m : ℕ} {y z : Fin m → ℝ} (hyz : ∀ i, y i ≤ z i) :
    dyadicOrderPotH L y ≤ dyadicOrderPotH L z :=
  Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sortedDesc_mono hyz k)
      (dyadicW_nonneg L k.val)

lemma dyadicOrderPotH_add_const {L m : ℕ} (hm : L + 1 ≤ m) (y : Fin m → ℝ) (c : ℝ) :
    dyadicOrderPotH L (fun i => y i + c) = dyadicOrderPotH L y + (totalWeight L : ℝ) * c := by
  unfold dyadicOrderPotH
  simp_rw [sortedDesc_add_const, mul_add, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_dyadicW_eq hm]

lemma continuous_dyadicOrderPotH (L m : ℕ) : Continuous (dyadicOrderPotH L (m := m)) :=
  continuous_finset_sum_local Finset.univ _ fun k _ => continuous_const.mul
      (continuous_sortedDesc k)

/-- Lower bound `W * x_{[L]} ≤ F(x)`. -/
lemma totalWeight_mul_sortedDesc_le_dyadicOrderPotH {L m : ℕ} (hm : L + 1 ≤ m) (x : Fin m → ℝ) :
    (totalWeight L : ℝ) * sortedDesc x ⟨L, hm⟩ ≤ dyadicOrderPotH L x := by
  rw [← sum_dyadicW_eq hm, Finset.sum_mul]
  unfold dyadicOrderPotH
  refine Finset.sum_le_sum fun k _ => ?_
  unfold dyadicW
  split_ifs with hk
  · exact mul_le_mul_of_nonneg_left (sortedDesc_antitone x (show k ≤ ⟨L, hm⟩ from hk))
        (by positivity)
  · simp

/-- Hybrid smoothed potential `G(x) = inf_y (F(y) + K(x - y))` (Eq. (5) of G4L-CAPACITY). -/
noncomputable def listHybridPot (L : ℕ) {m : ℕ} (lam A : ℝ) (x : Fin m → ℝ) : ℝ :=
  sInf (Set.range fun y : Fin m → ℝ => dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i))

lemma conjK_ge_neg_half_A_W_sq {L m : ℕ} (hm : 0 < m) (lam A : ℝ) {u : Fin m → ℝ}
    {i₀ : Fin m} (hi₀ : u i₀ = 0) :
    -((A / 2) * (totalWeight L : ℝ) ^ 2) ≤ conjK L lam A u := by
  have hW_pos : (0 : ℝ) < (totalWeight L : ℝ) := Nat.cast_pos.2 (totalWeight_pos L)
  let e : Fin m → ℝ := fun i => if i = i₀ then (totalWeight L : ℝ) else 0
  have he_mem : e ∈ wSimplex L m := by
    constructor
    · intro i; dsimp [e]; split_ifs <;> positivity
    · simp [e]
  have he_val : conjObj L lam A u e = -((A / 2) * (totalWeight L : ℝ) ^ 2) := by
    unfold conjObj regJ
    have h1 : ∑ i : Fin m, e i * u i = 0 := by simp [e, hi₀]
    have h2 : ∑ i : Fin m, e i * Real.log (e i / (totalWeight L : ℝ)) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      dsimp [e]; split_ifs
      · rw [div_self (ne_of_gt hW_pos), Real.log_one, mul_zero]
      · simp
    have h3 : ∑ i : Fin m, (e i) ^ 2 = (totalWeight L : ℝ) ^ 2 := by
      have : ∀ i : Fin m, (e i) ^ 2 = if i = i₀ then (totalWeight L : ℝ) ^ 2 else 0 := fun i => by
        dsimp [e]; split_ifs <;> simp
      simp [this]
    rw [h1, h2, h3]; ring
  rw [← he_val]
  exact conjObj_le_conjK L hm lam A u he_mem

/-- **Lemma 3a (Existence of minimizer `y` attaining `G(x)`).** -/
lemma exists_minimizer_listHybridPot {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ}
    (_hlam : 0 < lam) (_hA : 0 < A) (x : Fin m → ℝ) :
    ∃ y : Fin m → ℝ,
      dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i) = listHybridPot L lam A x ∧
      ∀ z : Fin m → ℝ, dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i) ≤
        dyadicOrderPotH L z + conjK L lam A (fun i => x i - z i) := by
  have hm0 : 0 < m := by omega
  let W : ℝ := (totalWeight L : ℝ)
  have hW_pos : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  let obj : (Fin m → ℝ) → ℝ := fun y => dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i)
  have hshift : ∀ y : Fin m → ℝ, ∀ c : ℝ, obj (fun i => y i + c) = obj y := by
    intro y c; dsimp [obj]
    rw [dyadicOrderPotH_add_const hm y c]
    have hsub : (fun i => x i - (y i + c)) = (fun i => (x i - y i) + (-c)) := by ext i; ring
    rw [hsub, conjK_add_const L hm0 lam A (-c)]; ring
  have hnorm : ∀ z : Fin m → ℝ, ∃ z' : Fin m → ℝ,
      obj z' = obj z ∧ (∀ i, x i ≤ z' i) ∧ (∃ i₀, z' i₀ = x i₀) := by
    intro z
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
    obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => z i - x i) hne
    let c := -(z i₀ - x i₀)
    refine ⟨fun i => z i + c, hshift z c, fun i => ?_, i₀, ?_⟩
    · have := hi₀_min i (Finset.mem_univ i); dsimp [c]; linarith
    · dsimp [c]; ring
  let xmin := sortedDesc x ⟨m - 1, by omega⟩
  have hxmin_le : ∀ i, xmin ≤ x i := fun i => by
    let k := (descPerm x).symm i
    have hk : k ≤ ⟨m - 1, by omega⟩ := by show k.1 ≤ m - 1; omega
    simpa [xmin, sortedDesc, k] using sortedDesc_antitone x hk
  let M : ℝ := max (sortedDesc x ⟨0, hm0⟩) (obj x + (A / 2) * W ^ 2 - (W - 1) * xmin + 1)
  let Box : Set (Fin m → ℝ) := Set.pi Set.univ fun i => Set.Icc (x i) M
  have hBox_compact : IsCompact Box := isCompact_univ_pi fun _ => isCompact_Icc
  have hx_mem : x ∈ Box :=
      fun i _ => ⟨le_rfl, le_trans (sortedDesc_zero_ge hm0 x i) (le_max_left _ _)⟩
  have hcont : Continuous obj :=
    (continuous_dyadicOrderPotH L m).add ((continuous_conjK L hm0 lam A).comp
      (continuous_pi fun i => continuous_const.sub (continuous_apply i)))
  obtain ⟨y, hy_mem, hy_min⟩ := hBox_compact.exists_isMinOn ⟨x, hx_mem⟩ hcont.continuousOn
  have hmin_all : ∀ z : Fin m → ℝ, obj y ≤ obj z := by
    intro z
    obtain ⟨z', hz'_eq, hz'_ge, i₀, hi₀⟩ := hnorm z
    rw [← hz'_eq]
    by_cases hz'_box : z' ∈ Box
    · exact hy_min hz'_box
    · have hex_j : ∃ j : Fin m, M < z' j := by
        by_contra hall; push Not at hall
        exact hz'_box fun i _ => ⟨hz'_ge i, hall i⟩
      obtain ⟨j, hj⟩ := hex_j
      have hK_ge : -((A / 2) * W ^ 2) ≤ conjK L lam A (fun i => x i - z' i) :=
        conjK_ge_neg_half_A_W_sq hm0 lam A (i₀ := i₀) (by linarith)
      have hz0 : M < sortedDesc z' ⟨0, hm0⟩ := lt_of_lt_of_le hj (sortedDesc_zero_ge hm0 z' j)
      have hzk_ge : ∀ k : Fin m, xmin ≤ sortedDesc z' k := fun k =>
        le_trans (hxmin_le (descPerm z' k)) (hz'_ge (descPerm z' k))
      -- `dyadicOrderPotH L z' ≥ 1 * sortedDesc z' 0 + (W - 1) * xmin`
      have hF_ge : sortedDesc z' ⟨0, hm0⟩ + (W - 1) * xmin ≤ dyadicOrderPotH L z' := by
        unfold dyadicOrderPotH
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
          (fun k => dyadicW L k.val * sortedDesc z' k) (Finset.mem_univ ⟨0, hm0⟩)
        rw [← hsplit]
        have hw0 : dyadicW L (⟨0, hm0⟩ : Fin m).val = 1 := by simp [dyadicW]
        rw [hw0, one_mul]
        have hsum_rest : ∑ k ∈ (Finset.univ : Finset (Fin m)).erase ⟨0,
            hm0⟩, dyadicW L k.val = W - 1 := by
          have htot := Finset.add_sum_erase (Finset.univ : Finset (Fin m))
            (fun k => dyadicW L k.val) (Finset.mem_univ ⟨0, hm0⟩)
          rw [sum_dyadicW_eq hm, hw0] at htot; linarith
        have hrest_ge : (W - 1) * xmin ≤
            ∑ k ∈ (Finset.univ : Finset (Fin m)).erase ⟨0, hm0⟩,
                dyadicW L k.val * sortedDesc z' k := by
          rw [← hsum_rest, Finset.sum_mul]
          exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
              (hzk_ge k) (dyadicW_nonneg L k.val)
        linarith
      have hM_ge : obj x + (A / 2) * W ^ 2 - (W - 1) * xmin + 1 ≤ M := le_max_right _ _
      have hy_le_x : obj y ≤ obj x := hy_min hx_mem
      dsimp [obj] at hy_le_x ⊢
      linarith
  have heq : obj y = listHybridPot L lam A x := by
    unfold listHybridPot
    refine le_antisymm ?_ ?_
    · refine le_csInf ⟨obj y, y, rfl⟩ ?_
      rintro v ⟨z, rfl⟩; exact hmin_all z
    · refine csInf_le ⟨obj y, ?_⟩ ⟨y, rfl⟩
      rintro v ⟨z, rfl⟩; exact hmin_all z
  exact ⟨y, heq, hmin_all⟩

lemma listHybridPot_le {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ} (hlam : 0 < lam) (hA : 0 < A)
    (x y : Fin m → ℝ) :
    listHybridPot L lam A x ≤ dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i) := by
  obtain ⟨y0, heq, hmin⟩ := exists_minimizer_listHybridPot hm hlam hA x
  rw [← heq]; exact hmin y

/-- **Lemma 3b (Eq. (6) upper bound at 0):** `G(0) ≤ (W / λ) ln m`. -/
lemma listHybridPot_zero_le {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) :
    listHybridPot L lam A (fun _ : Fin m => (0 : ℝ)) ≤ ((totalWeight L : ℝ) /
        lam) * Real.log (m : ℝ) := by
  have hm0 : 0 < m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm0
  let W : ℝ := (totalWeight L : ℝ)
  have hW_pos : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  have hle := listHybridPot_le hm hlam hA (fun _ => 0) (fun _ => 0)
  have hF0 : dyadicOrderPotH L (fun _ : Fin m => (0 : ℝ)) = 0 := by
    unfold dyadicOrderPotH sortedDesc; simp
  rw [hF0, zero_add] at hle
  refine le_trans hle ?_
  obtain ⟨p, hp, hp_eq, _⟩ := exists_maximizer_conjK L hm0 lam A (fun _ => (0 : ℝ) - 0)
  rw [← hp_eq]
  unfold conjObj regJ
  have hlin0 : (∑ i : Fin m, p i * ((0 : ℝ) - 0)) = 0 := by simp
  have hsq_nn : 0 ≤ (A / 2) * ∑ i : Fin m, (p i) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => sq_nonneg _)
  -- Entropy bound: `-(∑ p_i ln(p_i / W)) ≤ W ln m` via `∑ klScalar (p_i) (W / m) ≥ 0`
  have hent_le : -(∑ i : Fin m, p i * Real.log (p i / W)) ≤ W * Real.log (m : ℝ) := by
    have hkl : 0 ≤ ∑ i : Fin m, klScalar (p i) (W / (m : ℝ)) :=
      Finset.sum_nonneg fun i _ => klScalar_nonneg (hp.1 i) (div_pos hW_pos hm_pos)
    have hexp : ∑ i : Fin m, klScalar (p i) (W / (m : ℝ)) =
        (∑ i : Fin m, p i * Real.log (p i / W)) + W * Real.log (m : ℝ) := by
      have hterm : ∀ i : Fin m,
          klScalar (p i) (W / (m : ℝ)) =
          p i * Real.log (p i / W) + p i * Real.log (m : ℝ) - p i + W / (m : ℝ) := by
        intro i; unfold klScalar
        rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
        · rw [← h0]; simp
        · have hdiv : p i / (W / (m : ℝ)) = (p i / W) * (m : ℝ) := by
            field_simp [ne_of_gt hW_pos, ne_of_gt hm_pos]
          rw [hdiv, Real.log_mul (ne_of_gt (div_pos hpos hW_pos)) (ne_of_gt hm_pos)]; ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          ← Finset.sum_mul, hp.2]
      have hWm : ∑ _i : Fin m, (W / (m : ℝ)) = W := by simp; field_simp [ne_of_gt hm_pos]
      rw [hWm]; ring
    linarith
  rw [hlin0, zero_sub]
  have hmul := mul_le_mul_of_nonneg_left hent_le (le_of_lt (inv_pos.2 hlam))
  have hrew : lam⁻¹ * (W * Real.log (m : ℝ)) = (W / lam) * Real.log (m : ℝ) := by
    rw [div_eq_mul_inv]; ring
  linarith

/-- **Lemma 3c (Eq. (6) lower bound):** `F(x) - (A/2) W² ≤ G(x)`. -/
lemma dyadicOrderPotH_le_listHybridPot {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (x : Fin m → ℝ) :
    dyadicOrderPotH L x - (A / 2) * (totalWeight L : ℝ) ^ 2 ≤ listHybridPot L lam A x := by
  have hm0 : 0 < m := by omega
  obtain ⟨y, hy_eq, _⟩ := exists_minimizer_listHybridPot hm hlam hA x
  rw [← hy_eq]
  -- Shift `y` to `y' ≥ x` with `∃ i₀, y' i₀ = x i₀`
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm0⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, _, hi₀_min⟩ := Finset.exists_min_image Finset.univ (fun i => y i - x i) hne
  let c := -(y i₀ - x i₀)
  let y' : Fin m → ℝ := fun i => y i + c
  have hshift : dyadicOrderPotH L y' + conjK L lam A (fun i => x i - y' i) =
      dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i) := by
    dsimp [y']
    rw [dyadicOrderPotH_add_const hm y c]
    have hsub : (fun i => x i - (y i + c)) = fun i => (x i - y i) + (-c) := by ext i; ring
    rw [hsub, conjK_add_const L hm0 lam A (-c)]; ring
  rw [← hshift]
  have hy'_ge : ∀ i, x i ≤ y' i := fun i => by
    have := hi₀_min i (Finset.mem_univ i); dsimp [y', c]; linarith
  have hi₀_eq : x i₀ - y' i₀ = 0 := by dsimp [y', c]; ring
  have hF_ge : dyadicOrderPotH L x ≤ dyadicOrderPotH L y' := dyadicOrderPotH_mono L hy'_ge
  have hK_ge : -((A / 2) * (totalWeight L : ℝ) ^ 2) ≤ conjK L lam A (fun i => x i - y' i) :=
    conjK_ge_neg_half_A_W_sq hm0 lam A hi₀_eq
  linarith

/-! ### 4. Lemma 4: Exact Tie-Block Contact Structure (Eq. (8)) & Heavy Balancing (Eq. (7)) -/

/-- Exact single-coordinate perturbation formulas for `dyadicOrderPotH L` via tie-block endpoints `a
≤ b`. -/
lemma dyadicOrderPotH_tie_block_bounds {L m : ℕ} (y : Fin m → ℝ) (i : Fin m) :
    ∃ a b : Fin m,
      sortedDesc y a = y i ∧ sortedDesc y b = y i ∧
      (∀ k : Fin m, sortedDesc y k = y i → a ≤ k ∧ k ≤ b) ∧
      ∃ δ : ℝ, 0 < δ ∧
        (∀ h : ℝ, 0 < h → h ≤ δ →
          dyadicOrderPotH L (Function.update y i (y i + h)) = dyadicOrderPotH L y +
              dyadicW L a.val * h) ∧
        (∀ h : ℝ, 0 < h → h ≤ δ →
          dyadicOrderPotH L (Function.update y i (y i - h)) = dyadicOrderPotH L y -
              dyadicW L b.val * h) := by
  let S : Finset (Fin m) := Finset.univ.filter fun k => sortedDesc y k = y i
  have hS_ne : S.Nonempty :=
      ⟨(descPerm y).symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [sortedDesc]⟩⟩
  let a : Fin m := S.min' hS_ne
  let b : Fin m := S.max' hS_ne
  have ha_eq : sortedDesc y a = y i := (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hb_eq : sortedDesc y b = y i := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
  have hrange : ∀ k : Fin m, sortedDesc y k = y i → a ≤ k ∧ k ≤ b := fun k hk =>
    ⟨Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩),
     Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)⟩
  -- Define strict gap `δ > 0` to any value strictly different from `y i`
  let Dset : Finset (Fin m) := Finset.univ.filter fun j => y j ≠ y i
  have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ k : Fin m, sortedDesc y k ≠ y i → 2 *
      δ ≤ |sortedDesc y k - y i| := by
    by_cases hD : Dset.Nonempty
    · obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image Dset (fun j => |y j - y i|) hD
      have hne : y j₀ ≠ y i := (Finset.mem_filter.mp hj₀_mem).2
      have hpos : 0 < |y j₀ - y i| := abs_pos.mpr (sub_ne_zero.mpr hne)
      refine ⟨|y j₀ - y i| / 2, half_pos hpos, fun k hk => ?_⟩
      have hmem : descPerm y k ∈ Dset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
      have := hj₀_min (descPerm y k) hmem
      simp only [sortedDesc, Function.comp_apply]; linarith
    · refine ⟨1, by norm_num, fun k hk => ?_⟩
      exfalso; apply hD
      exact ⟨descPerm y k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
  obtain ⟨δ, hδ_pos, hδ_gap⟩ := hex_δ
  refine ⟨a, b, ha_eq, hb_eq, hrange, δ, hδ_pos, ?_, ?_⟩
  · -- Perturb up by `h ∈ (0, δ]`: rank `a` receives `y i + h`
    intro h hh0 hhδ
    let y' := Function.update y i (y i + h)
    let r := (descPerm y).symm i
    let σ : Equiv.Perm (Fin m) := (Equiv.swap a r).trans (descPerm y)
    have hy'_σ : ∀ k : Fin m, y' (σ k) = if k = a then y i + h else sortedDesc y k := by
      intro k
      by_cases hka : k = a
      · subst hka
        have hσa : σ a = i := by simp [σ, r]
        rw [hσa, ite_eq_left rfl]; simp [y']
      · rw [ite_eq_right hka]
        by_cases hkr : k = r
        · subst hkr
          have hσr : σ r = descPerm y a := by simp [σ]
          have hne_i : descPerm y a ≠ i := fun heq => hka (by
            have := congrArg (descPerm y).symm heq; simpa [r] using this.symm)
          rw [hσr]; dsimp [y']; rw [Function.update_of_ne hne_i]
          calc y (descPerm y a) = sortedDesc y a := rfl
            _ = y i := ha_eq
            _ = sortedDesc y r := by simp [sortedDesc, r]
        · have hσk : σ k = descPerm y k := by simp [σ, Equiv.swap_apply_of_ne_of_ne hka hkr]
          have hne_i : descPerm y k ≠ i := fun heq => hkr (by
            have := congrArg (descPerm y).symm heq; simpa [r] using this)
          rw [hσk]; dsimp [y']; rw [Function.update_of_ne hne_i]; rfl
    have hanti : Antitone (fun k => y' (σ k)) := by
      intro k1 k2 h12
      dsimp only
      rw [hy'_σ k1, hy'_σ k2]
      by_cases h1 : k1 = a
      · subst h1; rw [ite_eq_left rfl]
        by_cases h2 : k2 = a
        · subst h2; rw [ite_eq_left rfl]
        · rw [ite_eq_right h2]
          have := sortedDesc_antitone y h12
          linarith [ha_eq]
      · rw [ite_eq_right h1]
        by_cases h2 : k2 = a
        · subst h2; rw [ite_eq_left rfl]
          have hlt : k1 < a := lt_of_le_of_ne h12 h1
          have hge : y i ≤ sortedDesc y k1 := by rw [← ha_eq]; exact sortedDesc_antitone y h12
          have hne : sortedDesc y k1 ≠ y i := fun heq =>
            not_le_of_gt hlt (hrange k1 heq).1
          have hgap := hδ_gap k1 hne
          rw [abs_of_nonneg (by linarith)] at hgap
          linarith
        · rw [ite_eq_right h2]; exact sortedDesc_antitone y h12
    have hsort := sortedDesc_eq_of_antitone_perm y' σ hanti
    unfold dyadicOrderPotH
    have hdiff : ∑ k : Fin m, dyadicW L k.val * sortedDesc y' k -
        ∑ k : Fin m, dyadicW L k.val * sortedDesc y k = dyadicW L a.val * h := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin m,
          dyadicW L k.val * sortedDesc y' k - dyadicW L k.val * sortedDesc y k =
          if k = a then dyadicW L a.val * h else 0 := by
        intro k; rw [hsort k, hy'_σ k]
        split_ifs with hk
        · subst hk; rw [ha_eq]; ring
        · ring
      simp [hterm]
    linarith
  · -- Perturb down by `h ∈ (0, δ]`: rank `b` receives `y i - h`
    intro h hh0 hhδ
    let y' := Function.update y i (y i - h)
    let r := (descPerm y).symm i
    let σ : Equiv.Perm (Fin m) := (Equiv.swap b r).trans (descPerm y)
    have hy'_σ : ∀ k : Fin m, y' (σ k) = if k = b then y i - h else sortedDesc y k := by
      intro k
      by_cases hkb : k = b
      · subst hkb
        have hσb : σ b = i := by simp [σ, r]
        rw [hσb, ite_eq_left rfl]; simp [y']
      · rw [ite_eq_right hkb]
        by_cases hkr : k = r
        · subst hkr
          have hσr : σ r = descPerm y b := by simp [σ]
          have hne_i : descPerm y b ≠ i := fun heq => hkb (by
            have := congrArg (descPerm y).symm heq; simpa [r] using this.symm)
          rw [hσr]; dsimp [y']; rw [Function.update_of_ne hne_i]
          calc y (descPerm y b) = sortedDesc y b := rfl
            _ = y i := hb_eq
            _ = sortedDesc y r := by simp [sortedDesc, r]
        · have hσk : σ k = descPerm y k := by simp [σ, Equiv.swap_apply_of_ne_of_ne hkb hkr]
          have hne_i : descPerm y k ≠ i := fun heq => hkr (by
            have := congrArg (descPerm y).symm heq; simpa [r] using this)
          rw [hσk]; dsimp [y']; rw [Function.update_of_ne hne_i]; rfl
    have hanti : Antitone (fun k => y' (σ k)) := by
      intro k1 k2 h12
      dsimp only
      rw [hy'_σ k1, hy'_σ k2]
      by_cases h1 : k1 = b
      · subst h1; rw [ite_eq_left rfl]
        by_cases h2 : k2 = b
        · subst h2; rw [ite_eq_left rfl]
        · rw [ite_eq_right h2]
          have hlt : b < k2 := lt_of_le_of_ne h12 (Ne.symm h2)
          have hle : sortedDesc y k2 ≤ y i := by rw [← hb_eq]; exact sortedDesc_antitone y h12
          have hne : sortedDesc y k2 ≠ y i := fun heq =>
            not_le_of_gt hlt (hrange k2 heq).2
          have hgap := hδ_gap k2 hne
          rw [abs_of_neg (by linarith [lt_of_le_of_ne hle hne])] at hgap
          linarith
      · rw [ite_eq_right h1]
        by_cases h2 : k2 = b
        · subst h2; rw [ite_eq_left rfl]
          have := sortedDesc_antitone y h12
          linarith [hb_eq]
        · rw [ite_eq_right h2]; exact sortedDesc_antitone y h12
    have hsort := sortedDesc_eq_of_antitone_perm y' σ hanti
    unfold dyadicOrderPotH
    have hdiff : ∑ k : Fin m, dyadicW L k.val * sortedDesc y' k -
        ∑ k : Fin m, dyadicW L k.val * sortedDesc y k = -(dyadicW L b.val * h) := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ k : Fin m,
          dyadicW L k.val * sortedDesc y' k - dyadicW L k.val * sortedDesc y k =
          if k = b then -(dyadicW L b.val * h) else 0 := by
        intro k; rw [hsort k, hy'_σ k]
        split_ifs with hk
        · subst hk; rw [hb_eq]; ring
        · ring
      simp [hterm]
    linarith

/-- **Lemma 4a (Contact structure at a minimizer `y` of `G(x)`, Eq. (8)):**
There exists `d ≤ L` such that in descending order of `y`:
- `p (descPerm y k) = 2^k` for all `k < d`,
- `0 < p (descPerm y k) ≤ 2^d` for all `k ≥ d`. -/
lemma minimizer_dyadic_structure {L m : ℕ} (hm : L + 1 ≤ m) {lam A : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) {x y p : Fin m → ℝ}
    (hy_min : ∀ z : Fin m → ℝ, dyadicOrderPotH L y + conjK L lam A (fun i => x i - y i) ≤
        dyadicOrderPotH L z + conjK L lam A (fun i => x i - z i))
    (hp : p ∈ wSimplex L m)
    (hp_eq : conjObj L lam A (fun i => x i - y i) p = conjK L lam A (fun i => x i - y i))
    (hp_max : ∀ q ∈ wSimplex L m, conjObj L lam A (fun i => x i - y i) q ≤
        conjObj L lam A (fun i => x i - y i) p) :
    ∃ d : ℕ, d ≤ L ∧
      (∀ k : Fin m, k.val < d → p (descPerm y k) = (2 : ℝ) ^ k.val) ∧
      (∀ k : Fin m, d ≤ k.val → 0 ≤ p (descPerm y k) ∧ p (descPerm y k) ≤ (2 : ℝ) ^ d) := by
  have hm0 : 0 < m := by omega
  let u : Fin m → ℝ := fun i => x i - y i
  have hpi_pos : ∀ i, 0 < p i := maximizer_pos hlam hA hp hp_max
  -- `(1/A)`-smoothness upper & lower directional bounds
  have hbound_upper : ∀ (i : Fin m) (c δ : ℝ), 0 < δ →
      (∀ h : ℝ, 0 < h → h ≤ δ →
        dyadicOrderPotH L (Function.update y i (y i + h)) ≤ dyadicOrderPotH L y + c * h) →
      p i ≤ c := by
    intro i c δ hδ hF
    by_contra hgt; push Not at hgt
    let h := min δ (A * (p i - c))
    have hh_pos : 0 < h := lt_min hδ (mul_pos hA (by linarith))
    have hopt := hy_min (Function.update y i (y i + h))
    have hF_le := hF h hh_pos (min_le_left _ _)
    let v : Fin m → ℝ := fun k => if k = i then -h else 0
    have huv : (fun k => x k - Function.update y i (y i + h) k) = fun k => u k + v k := by
      ext k; dsimp [u, v]
      by_cases hk : k = i
      · subst hk; simp; ring
      · rw [Function.update_of_ne hk, ite_eq_right hk]; ring
    have hsm := conjK_smooth hm0 hlam hA hp hp_eq hp_max v
    have hdot : ∑ k : Fin m, p k * v k = -(p i * h) := by
      have : ∀ k : Fin m, p k * v k = if k = i then -(p i * h) else 0 := fun k => by
        dsimp [v]; by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      simp [this]
    have hsq : ∑ k : Fin m, (v k) ^ 2 = h ^ 2 := by
      have : ∀ k : Fin m, (v k) ^ 2 = if k = i then h ^ 2 else 0 := fun k => by
        dsimp [v]; split_ifs <;> ring
      simp [this]
    rw [← huv, hdot, hsq] at hsm
    have hle_half : h ≤ A * (p i - c) := min_le_right _ _
    have hcomb : (p i - c) * h ≤ h ^ 2 / (2 * A) := by
      have : (1 / (2 * A)) * h ^ 2 = h ^ 2 / (2 * A) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * A)
    have hcancel : 2 * A * (h ^ 2 / (2 * A)) = h ^ 2 := by field_simp [ne_of_gt hA]
    rw [hcancel] at hmul; nlinarith
  have hbound_lower : ∀ (i : Fin m) (c δ : ℝ), 0 < δ →
      (∀ h : ℝ, 0 < h → h ≤ δ →
        dyadicOrderPotH L (Function.update y i (y i - h)) ≤ dyadicOrderPotH L y - c * h) →
      c ≤ p i := by
    intro i c δ hδ hF
    by_contra hlt; push Not at hlt
    let h := min δ (A * (c - p i))
    have hh_pos : 0 < h := lt_min hδ (mul_pos hA (by linarith))
    have hopt := hy_min (Function.update y i (y i - h))
    have hF_le := hF h hh_pos (min_le_left _ _)
    let v : Fin m → ℝ := fun k => if k = i then h else 0
    have huv : (fun k => x k - Function.update y i (y i - h) k) = fun k => u k + v k := by
      ext k; dsimp [u, v]
      by_cases hk : k = i
      · subst hk; simp; ring
      · rw [Function.update_of_ne hk, ite_eq_right hk]; ring
    have hsm := conjK_smooth hm0 hlam hA hp hp_eq hp_max v
    have hdot : ∑ k : Fin m, p k * v k = p i * h := by
      have : ∀ k : Fin m, p k * v k = if k = i then p i * h else 0 := fun k => by
        dsimp [v]; by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      simp [this]
    have hsq : ∑ k : Fin m, (v k) ^ 2 = h ^ 2 := by
      have : ∀ k : Fin m, (v k) ^ 2 = if k = i then h ^ 2 else 0 := fun k => by
        dsimp [v]; split_ifs <;> ring
      simp [this]
    rw [← huv, hdot, hsq] at hsm
    have hle_half : h ≤ A * (c - p i) := min_le_right _ _
    have hcomb : (c - p i) * h ≤ h ^ 2 / (2 * A) := by
      have : (1 / (2 * A)) * h ^ 2 = h ^ 2 / (2 * A) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * A)
    have hcancel : 2 * A * (h ^ 2 / (2 * A)) = h ^ 2 := by field_simp [ne_of_gt hA]
    rw [hcancel] at hmul; nlinarith
  -- Equation (8) for every coordinate `i`: `w_b ≤ p_i ≤ w_a`
  have htie_ineq : ∀ i : Fin m, ∃ a b : Fin m,
      sortedDesc y a = y i ∧ sortedDesc y b = y i ∧
      (∀ k : Fin m, sortedDesc y k = y i → a ≤ k ∧ k ≤ b) ∧
      dyadicW L b.val ≤ p i ∧ p i ≤ dyadicW L a.val := by
    intro i
    obtain ⟨a, b, ha, hb, hrange, δ, hδ, hup, hdn⟩ := dyadicOrderPotH_tie_block_bounds (L := L) y i
    exact ⟨a, b, ha, hb, hrange,
      hbound_lower i (dyadicW L b.val) δ hδ (fun h h0 hle => le_of_eq (hdn h h0 hle)),
      hbound_upper i (dyadicW L a.val) δ hδ (fun h h0 hle => le_of_eq (hup h h0 hle))⟩
  -- Define `d := #{k : sortedDesc y k > sortedDesc y L}`
  let d : ℕ := (Finset.univ.filter fun k : Fin m => sortedDesc y ⟨L, hm⟩ < sortedDesc y k).card
  have hd_iff : ∀ k : Fin m, sortedDesc y ⟨L, hm⟩ < sortedDesc y k ↔ k.val < d := by
    -- By antitone, `{k | sortedDesc y L < sortedDesc y k}` is an initial segment `{k | k.val < d}`.
    let S := Finset.univ.filter fun k : Fin m => sortedDesc y ⟨L, hm⟩ < sortedDesc y k
    have hdown : ∀ k1 k2 : Fin m, k1 ≤ k2 → k2 ∈ S → k1 ∈ S := fun k1 k2 h12 hk2 => by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk2 ⊢
      exact lt_of_lt_of_le hk2 (sortedDesc_antitone y h12)
    have hSeq : S = Finset.univ.filter fun k : Fin m => k.val < d := by
      -- Every downward-closed subset of `Fin m` equals `{k | k.val < card}`
      have hcard_lt : ∀ r : ℕ, r ≤ m → (Finset.univ.filter fun k :
          Fin m => k.val < r).card = r := by
        intro r hr
        let e : Fin r ↪ Fin m :=
            ⟨fun i => ⟨i.1, by omega⟩, fun i j h => Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)⟩
        have hF : (Finset.univ.filter fun k : Fin m => k.val < r) = Finset.univ.map e := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, e]
          constructor
          · intro hk; exact ⟨⟨k.1, hk⟩, rfl⟩
          · rintro ⟨i, rfl⟩; exact i.2
        rw [hF, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      by_cases hne : (Finset.univ \ S).Nonempty
      · let k0 := (Finset.univ \ S).min' hne
        have hk0_not : k0 ∉ S := (Finset.mem_sdiff.mp (Finset.min'_mem _ hne)).2
        have hS_eq_k0 : S = Finset.univ.filter fun k : Fin m => k.val < k0.val := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hk
            by_contra hge; push Not at hge
            exact hk0_not (hdown k0 k hge hk)
          · intro hlt
            by_contra hk_not
            have hk_mem : k ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_not⟩
            have := Finset.min'_le _ k hk_mem
            omega
        have hd_eq : d = k0.val := by
          change S.card = k0.val
          rw [hS_eq_k0, hcard_lt k0.val (le_of_lt k0.2)]
        rw [hd_eq]; exact hS_eq_k0
      · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
        have hSuniv : S = Finset.univ := Finset.Subset.antisymm (Finset.subset_univ _) hne
        have hd_m : d = m := by change S.card = m; rw [hSuniv, Finset.card_univ, Fintype.card_fin]
        rw [hSuniv, hd_m]; ext k; simp
    intro k
    have : k ∈ S ↔ k ∈ Finset.univ.filter (fun k : Fin m => k.val < d) := by rw [hSeq]
    simpa [S] using this
  have hd_le_L : d ≤ L := by
    by_contra hgt; push Not at hgt
    have := (hd_iff ⟨L, hm⟩).mpr hgt
    exact lt_irrefl _ this
  refine ⟨d, hd_le_L, ?_, ?_⟩
  · -- Head `k < d`: strict monotonicity of `2^r` forces `a = b = k`, so `p (descPerm y k) = 2^k`
    intro k hk
    obtain ⟨a, b, ha_eq, hb_eq, hrange, hlb, hub⟩ := htie_ineq (descPerm y k)
    have hka : a ≤ k := (hrange k rfl).1
    have hkb : k ≤ b := (hrange k rfl).2
    have ha_lt : a.val < d := (hd_iff a).mp (by rw [ha_eq]; exact (hd_iff k).mpr hk)
    have hb_lt : b.val < d := (hd_iff b).mp (by rw [hb_eq]; exact (hd_iff k).mpr hk)
    have hwa : dyadicW L a.val = (2 : ℝ) ^ a.val := by unfold dyadicW; rw [ite_eq_left (by omega)]
    have hwb : dyadicW L b.val = (2 : ℝ) ^ b.val := by unfold dyadicW; rw [ite_eq_left (by omega)]
    rw [hwa] at hub; rw [hwb] at hlb
    have hab_pow : (2 : ℝ) ^ b.val ≤ (2 : ℝ) ^ a.val := le_trans hlb hub
    have hab_le : b.val ≤ a.val := by
      by_contra hlt; push Not at hlt
      have hstr : (2 : ℝ) ^ a.val < (2 : ℝ) ^ b.val :=
        pow_lt_pow_right₀ (by norm_num) hlt
      linarith
    have ha_eq_k : a.val = k.val := by omega
    have hb_eq_k : b.val = k.val := by omega
    rw [ha_eq_k] at hub; rw [hb_eq_k] at hlb
    exact le_antisymm hub hlb
  · -- Tail `k ≥ d`: since `p_i > 0`, `sortedDesc y k = sortedDesc y L` and `a = d`, so `p_i ≤ 2^d`
    intro k hk
    refine ⟨hp.1 _, ?_⟩
    obtain ⟨a, b, ha_eq, hb_eq, hrange, _, hub⟩ := htie_ineq (descPerm y k)
    have hle_L : sortedDesc y k ≤ sortedDesc y ⟨L, hm⟩ := by
      by_contra hgt; push Not at hgt
      have := (hd_iff k).mp hgt; omega
    -- Cannot have `sortedDesc y k < sortedDesc y L`, because then `L < a`, giving `0 < p ≤ dyadicW
    -- L a = 0`.
    have hnot_lt : ¬sortedDesc y k < sortedDesc y ⟨L, hm⟩ := by
      intro hlt
      have ha_gt_L : L < a.val := by
        by_contra hle; push Not at hle
        have := sortedDesc_antitone y (show a ≤ ⟨L, hm⟩ from hle)
        have : sortedDesc y a = sortedDesc y k := ha_eq
        linarith
      have hwa0 : dyadicW L a.val = 0 := by unfold dyadicW; rw [ite_eq_right (by omega)]
      rw [hwa0] at hub
      linarith [hpi_pos (descPerm y k)]
    have heq_L : sortedDesc y k = sortedDesc y ⟨L, hm⟩ := le_antisymm hle_L (not_lt.mp hnot_lt)
    -- Therefore `a = ⟨d, _⟩`.
    have ha_ge_d : d ≤ a.val := by
      by_contra hlt; push Not at hlt
      have := (hd_iff a).mpr hlt
      have : sortedDesc y a = sortedDesc y k := ha_eq
      linarith
    have ha_le_d : a.val ≤ d := by
      have hd_eq_L : sortedDesc y ⟨d, by omega⟩ = sortedDesc y ⟨L, hm⟩ := by
        refine le_antisymm ?_ (sortedDesc_antitone y (show (⟨d, by omega⟩ : Fin m) ≤
            ⟨L, hm⟩ from hd_le_L))
        by_contra hgt; push Not at hgt
        have := (hd_iff ⟨d, by omega⟩).mp hgt
        exact lt_irrefl d this
      exact (hrange ⟨d, by omega⟩ (hd_eq_L.trans heq_L.symm)).1
    have ha_eq_d : a.val = d := le_antisymm ha_le_d ha_ge_d
    have hwa : dyadicW L a.val = (2 : ℝ) ^ d := by unfold dyadicW; rw [ha_eq_d, ite_eq_left hd_le_L]
    rwa [hwa] at hub

/-! ### 5. Lemma 6: Simultaneous Two-Branch Step Bound (Eq. (11) of G4L-CAPACITY) -/

/-- Discrete sign stepping on finset `B` with weights in `[0, η]`:
for any `z* ∈ [-T, T]`, there exist signs `s_i ∈ {±1}` with `|∑_{i ∈ B} w i * s i - z*| ≤ η`. -/
lemma exists_signs_near_target {m : ℕ} (B : Finset (Fin m)) (w : Fin m → ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hw0 : ∀ i ∈ B, 0 ≤ w i) (hwη : ∀ i ∈ B, w i ≤ η)
    (zStar : ℝ) (hz1 : -(∑ i ∈ B, w i) ≤ zStar) (hz2 : zStar ≤ ∑ i ∈ B, w i) :
    ∃ s : Fin m → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ |(∑ i ∈ B, w i * s i) - zStar| ≤ η := by
  induction B using Finset.induction_on generalizing zStar with
  | empty =>
    simp only [Finset.sum_empty, neg_zero] at hz1 hz2 ⊢
    have hz0 : zStar = 0 := le_antisymm hz2 hz1
    exact ⟨fun _ => 1, fun _ => Or.inl rfl, by simpa [hz0] using hη⟩
  | @insert a B' ha ih =>
    have hw0' : ∀ i ∈ B', 0 ≤ w i := fun i hi => hw0 i (Finset.mem_insert_of_mem hi)
    have hwη' : ∀ i ∈ B', w i ≤ η := fun i hi => hwη i (Finset.mem_insert_of_mem hi)
    have hwa0 : 0 ≤ w a := hw0 a (Finset.mem_insert_self a B')
    have hwaη : w a ≤ η := hwη a (Finset.mem_insert_self a B')
    rw [Finset.sum_insert ha] at hz1 hz2
    let T' := ∑ i ∈ B', w i
    have hT'0 : 0 ≤ T' := Finset.sum_nonneg hw0'
    by_cases hpos : 0 ≤ zStar
    · by_cases hin : -T' ≤ zStar - w a
      · obtain ⟨s', hs', herr⟩ := ih hw0' hwη' (zStar - w a) hin (by linarith)
        let s := Function.update s' a (1 : ℝ)
        have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := by
          intro i; by_cases hi : i = a
          · rw [hi]; simp [s]
          · rw [show s i = s' i from Function.update_of_ne hi _ _]; exact hs' i
        refine ⟨s, hs_pm, ?_⟩
        rw [Finset.sum_insert ha]
        have hrest : ∑ i ∈ B', w i * s i = ∑ i ∈ B', w i * s' i :=
          Finset.sum_congr rfl fun i hi => by
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [s, Function.update_of_ne hne]
        rw [hrest, show s a = 1 from Function.update_self a 1 s']
        have heq : w a * 1 + ∑ i ∈ B', w i * s' i - zStar = (∑ i ∈ B',
            w i * s' i) - (zStar - w a) := by ring
        rw [heq]; exact herr
      · push Not at hin
        let s : Fin m → ℝ := fun i => if i = a then 1 else -1
        refine ⟨s, fun i => by dsimp [s]; split_ifs <;> simp, ?_⟩
        rw [Finset.sum_insert ha]
        have hrest : ∑ i ∈ B', w i * s i = -T' := by
          dsimp [T', s]; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          rw [ite_eq_right hne]; ring
        rw [hrest, show s a = 1 by simp [s], mul_one]
        rw [abs_le]; constructor <;> linarith
    · push Not at hpos
      by_cases hin : zStar + w a ≤ T'
      · obtain ⟨s', hs', herr⟩ := ih hw0' hwη' (zStar + w a) (by linarith) hin
        let s := Function.update s' a (-1 : ℝ)
        have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := by
          intro i; by_cases hi : i = a
          · rw [hi]; simp [s]
          · rw [show s i = s' i from Function.update_of_ne hi _ _]; exact hs' i
        refine ⟨s, hs_pm, ?_⟩
        rw [Finset.sum_insert ha]
        have hrest : ∑ i ∈ B', w i * s i = ∑ i ∈ B', w i * s' i :=
          Finset.sum_congr rfl fun i hi => by
            have hne : i ≠ a := fun h => ha (h ▸ hi)
            simp [s, Function.update_of_ne hne]
        rw [hrest, show s a = -1 from Function.update_self a (-1) s']
        have heq : w a * (-1) + ∑ i ∈ B', w i * s' i - zStar = (∑ i ∈ B',
            w i * s' i) - (zStar + w a) := by ring
        rw [heq]; exact herr
      · push Not at hin
        let s : Fin m → ℝ := fun i => if i = a then -1 else 1
        refine ⟨s, fun i => by dsimp [s]; split_ifs <;> simp, ?_⟩
        rw [Finset.sum_insert ha]
        have hrest : ∑ i ∈ B', w i * s i = T' := by
          dsimp [T', s]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ a := fun h => ha (h ▸ hi)
          rw [ite_eq_right hne]; ring
        rw [hrest, show s a = -1 by simp [s]]
        rw [abs_le]; constructor <;> linarith

/-- Standalone pure-real cancellation bound for the `0 ≤ D ≤ T ≤ W` branch of Lemma 6 (Eq. (12)). -/
lemma light_cancel_bound_W {lam D T W z η : ℝ} (hlam : 0 < lam) (hD0 : 0 ≤ D)
    (hTD : D ≤ T) (hTpos : 0 < T) (hTW : T ≤ W)
    (hz_abs : |z| ≤ T) (hdist : |z - (-T * (Real.tanh (lam * D / T) / Real.tanh lam))| ≤ η)
    (b : ℝ) (hb : b = 1 ∨ b = -1) :
    b * D + (T / lam) * Real.log (Real.cosh lam + b * (z / T) * Real.sinh lam) ≤
      (W / lam) * Real.log (Real.cosh lam) + (Real.exp lam * Real.sinh lam / lam) * η := by
  have hTne : T ≠ 0 := ne_of_gt hTpos
  have hsh_pos : 0 < Real.sinh lam := by
    rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.2 (show -lam < lam by linarith)]
  have hth_pos : 0 < Real.tanh lam := by
    rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh_pos (Real.cosh_pos lam)
  have harg_le : lam * D / T ≤ lam := by rw [div_le_iff₀ hTpos]; nlinarith
  have harg_nn : 0 ≤ lam * D / T := div_nonneg (mul_nonneg (le_of_lt hlam) hD0) (le_of_lt hTpos)
  have hth_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.tanh u ≤ Real.tanh v := by
    intro u v _ huv
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
        div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v)]
    have hdiff : Real.sinh v * Real.cosh u - Real.sinh u * Real.cosh v = Real.sinh (v - u) := by
      rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
      have h1 : Real.exp (v - u) = Real.exp v * Real.exp (-u) := by rw [← Real.exp_add]; rfl
      have h2 : Real.exp (-(v - u)) = Real.exp (-v) * Real.exp u := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [h1, h2]; ring
    have hsh_nn : 0 ≤ Real.sinh (v - u) := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -(v - u) ≤ v - u by linarith)]
    linarith
  have hth_nn : 0 ≤ Real.tanh (lam * D / T) := by
    have := hth_mono 0 (lam * D / T) le_rfl harg_nn; simpa using this
  have hth_le : Real.tanh (lam * D / T) ≤ Real.tanh lam := hth_mono _ _ harg_nn harg_le
  set zStar : ℝ := -T * (Real.tanh (lam * D / T) / Real.tanh lam)
  have hzStar_abs : |zStar / T| ≤ 1 := by
    have hrat1 : Real.tanh (lam * D / T) / Real.tanh lam ≤ 1 := (div_le_one hth_pos).2 hth_le
    have hrat0 : 0 ≤ Real.tanh (lam * D / T) / Real.tanh lam := div_nonneg hth_nn (le_of_lt hth_pos)
    have hzT : zStar / T = -(Real.tanh (lam * D / T) / Real.tanh lam) := by
      dsimp [zStar]; field_simp [hTne]
    rw [hzT, abs_neg, abs_of_nonneg hrat0]; exact hrat1
  let f : ℝ → ℝ → ℝ :=
      fun s w => s * D + (T / lam) * Real.log (Real.cosh lam + s * (w / T) * Real.sinh lam)
  have hratio_star : (Real.cosh lam + (zStar / T) * Real.sinh lam) /
      (Real.cosh lam - (zStar / T) * Real.sinh lam) = Real.exp (-2 * (lam * D / T)) := by
    have hzT : zStar / T = -(Real.tanh (lam * D / T) / Real.tanh lam) := by
      dsimp [zStar]; field_simp [hTne]
    rw [hzT]
    have hth_eq : (Real.tanh (lam * D / T) / Real.tanh lam) * Real.sinh lam =
        Real.tanh (lam * D / T) * Real.cosh lam := by
      rw [Real.tanh_eq_sinh_div_cosh lam]
      field_simp [ne_of_gt (Real.cosh_pos lam), ne_of_gt hsh_pos]
    have hch_ne : Real.cosh lam ≠ 0 := ne_of_gt (Real.cosh_pos lam)
    have h1 : Real.cosh lam + -(Real.tanh (lam * D / T) / Real.tanh lam) * Real.sinh lam =
        Real.cosh lam * (1 - Real.tanh (lam * D / T)) := by linarith [hth_eq]
    have h2 : Real.cosh lam - -(Real.tanh (lam * D / T) / Real.tanh lam) * Real.sinh lam =
        Real.cosh lam * (1 + Real.tanh (lam * D / T)) := by linarith [hth_eq]
    rw [h1, h2, mul_div_mul_left _ _ hch_ne]
    set u0 := lam * D / T
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hcu : (Real.exp u0 + Real.exp (-u0)) / 2 ≠ 0 := by
      rw [← Real.cosh_eq]; exact ne_of_gt (Real.cosh_pos u0)
    have h1p : 1 + (Real.exp u0 - Real.exp (-u0)) / 2 / ((Real.exp u0 + Real.exp (-u0)) / 2) =
        2 * Real.exp u0 / (Real.exp u0 + Real.exp (-u0)) := by field_simp [hcu]; ring
    have h1m : 1 - (Real.exp u0 - Real.exp (-u0)) / 2 / ((Real.exp u0 + Real.exp (-u0)) / 2) =
        2 * Real.exp (-u0) / (Real.exp u0 + Real.exp (-u0)) := by field_simp [hcu]; ring
    rw [h1m, h1p, div_div_div_cancel_right₀ (by linarith [Real.exp_pos u0, Real.exp_pos (-u0)]),
        mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.exp_sub]
    congr 1; ring
  have harg_ge : ∀ s w : ℝ, (s = 1 ∨ s = -1) → |w / T| ≤ 1 →
      Real.exp (-lam) ≤ Real.cosh lam + s * (w / T) * Real.sinh lam := by
    intro s w hs hw
    have hsw : -1 ≤ s * (w / T) := by
      have := abs_le.mp hw; rcases hs with rfl | rfl <;> linarith
    have hmul := mul_le_mul_of_nonneg_right hsw (le_of_lt hsh_pos)
    have hcs : Real.cosh lam - Real.sinh lam = Real.exp (-lam) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    linarith
  have hp1 : 0 < Real.cosh lam + zStar / T * Real.sinh lam := by
    simpa [one_mul] using lt_of_lt_of_le (Real.exp_pos _) (harg_ge 1 zStar (Or.inl rfl) hzStar_abs)
  have hm1 : 0 < Real.cosh lam - zStar / T * Real.sinh lam := by
    have : Real.cosh lam + (-1) * (zStar / T) * Real.sinh lam = Real.cosh lam -
        zStar / T * Real.sinh lam := by ring
    linarith [lt_of_lt_of_le (Real.exp_pos _) (harg_ge (-1) zStar (Or.inr rfl) hzStar_abs)]
  have hf_eq : f 1 zStar = f (-1) zStar := by
    dsimp [f]; simp only [one_mul, neg_one_mul]
    have hlog_diff : Real.log (Real.cosh lam + zStar / T * Real.sinh lam) -
        Real.log (Real.cosh lam - zStar / T * Real.sinh lam) = -2 * (lam * D / T) := by
      rw [← Real.log_div (ne_of_gt hp1) (ne_of_gt hm1), hratio_star, Real.log_exp]
    have hmul : T / lam * (-2 * (lam * D / T)) = -2 * D := by field_simp [ne_of_gt hlam, hTne]
    have hsub : Real.cosh lam + -(zStar / T) * Real.sinh lam = Real.cosh lam -
        zStar / T * Real.sinh lam := by ring
    rw [hsub]; linarith [congrArg (fun t => T / lam * t) hlog_diff]
  have hf_star_le : f b zStar ≤ (W / lam) * Real.log (Real.cosh lam) := by
    have hval : f b zStar = (f 1 zStar + f (-1) zStar) / 2 := by
      rcases hb with rfl | rfl <;> linarith [hf_eq]
    rw [hval]; dsimp [f]; simp only [one_mul, neg_one_mul]
    have hsub : Real.cosh lam + -(zStar / T) * Real.sinh lam = Real.cosh lam -
        zStar / T * Real.sinh lam := by ring
    rw [hsub]
    have hprod_le : (Real.cosh lam + zStar / T * Real.sinh lam) *
        (Real.cosh lam - zStar / T * Real.sinh lam) ≤ (Real.cosh lam) ^ 2 := by
      nlinarith [sq_nonneg (zStar / T * Real.sinh lam)]
    have hlog_sum : Real.log (Real.cosh lam + zStar / T * Real.sinh lam) +
        Real.log (Real.cosh lam - zStar / T * Real.sinh lam) ≤ 2 * Real.log (Real.cosh lam) := by
      rw [← Real.log_mul (ne_of_gt hp1) (ne_of_gt hm1)]
      have := Real.log_le_log (mul_pos hp1 hm1) hprod_le
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlog_nn : 0 ≤ Real.log (Real.cosh lam) := Real.log_nonneg (Real.one_le_cosh lam)
    have hTlam : (T / lam) * Real.log (Real.cosh lam) ≤ (W / lam) * Real.log (Real.cosh lam) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hTW (le_of_lt hlam)) hlog_nn
    have havg := mul_le_mul_of_nonneg_left hlog_sum (by positivity : 0 ≤ T / lam)
    linarith
  have hz_div : |z / T| ≤ 1 := by rw [abs_div, abs_of_pos hTpos, div_le_one hTpos]; exact hz_abs
  let u1 := Real.cosh lam + b * (z / T) * Real.sinh lam
  let v1 := Real.cosh lam + b * (zStar / T) * Real.sinh lam
  have hu1_pos : 0 < u1 := lt_of_lt_of_le (Real.exp_pos _) (harg_ge b z hb hz_div)
  have hv1_ge : Real.exp (-lam) ≤ v1 := harg_ge b zStar hb hzStar_abs
  have hv1_pos : 0 < v1 := lt_of_lt_of_le (Real.exp_pos _) hv1_ge
  have hlog_diff : Real.log u1 - Real.log v1 ≤ (u1 - v1) / v1 := by
    rw [← Real.log_div (ne_of_gt hu1_pos) (ne_of_gt hv1_pos)]
    have h := Real.log_le_sub_one_of_pos (div_pos hu1_pos hv1_pos)
    have : u1 / v1 - 1 = (u1 - v1) / v1 := by field_simp [ne_of_gt hv1_pos]
    linarith
  have hdiff_abs : |u1 - v1| ≤ (η / T) * Real.sinh lam := by
    have hrew : u1 - v1 = b * ((z - zStar) / T) * Real.sinh lam := by dsimp [u1, v1]; ring
    rw [hrew, abs_mul, abs_mul, abs_div, abs_of_pos hTpos, abs_of_pos hsh_pos]
    have hb1 : |b| = 1 := by rcases hb with rfl | rfl <;> simp
    rw [hb1, one_mul]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdist
        (le_of_lt hTpos)) (le_of_lt hsh_pos)
  have hη_nn : 0 ≤ η := le_trans (abs_nonneg _) hdist
  have hquot : (u1 - v1) / v1 ≤ Real.exp lam * (η / T) * Real.sinh lam := by
    calc (u1 - v1) / v1 ≤ |u1 - v1| / v1 :=
        div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hv1_pos)
      _ ≤ ((η / T) * Real.sinh lam) / Real.exp (-lam) :=
          div_le_div₀ (by positivity) hdiff_abs (Real.exp_pos _) hv1_ge
      _ = Real.exp lam * (η / T) * Real.sinh lam := by rw [Real.exp_neg, div_inv_eq_mul]; ring
  have hmul := mul_le_mul_of_nonneg_left (le_trans hlog_diff hquot) (by positivity : 0 ≤ T / lam)
  have hcancel : T / lam * (Real.exp lam * (η / T) * Real.sinh lam) =
      (Real.exp lam * Real.sinh lam / lam) * η := by
    field_simp [hTne, ne_of_gt hlam]
  have hlip : f b z ≤ f b zStar + (Real.exp lam * Real.sinh lam / lam) * η := by
    dsimp [f, u1, v1] at hmul ⊢; linarith
  linarith [hlip, hf_star_le]

/-- **Lemma 6 (Simultaneous two-branch step bound, Equation (11) of G4L-CAPACITY).**
Given any state `x : Fin m → ℝ` (`L + 1 ≤ m`), `λ > 0`, `A > 0`, `0 < η < 1`,
there exists a deterministic bit assignment `s_b : Fin m → Bool` such that for BOTH
adversary choices `b : Bool`:
`G(x + signVal b * signVal ∘ s_b) - G(x) ≤ max 1 (W ln(cosh λ) / λ) + 2 W / (A η) + K_λ η`. -/
theorem listHybridPot_step {L m : ℕ} (hm : L + 1 ≤ m) {lam A η : ℝ}
    (hlam : 0 < lam) (hA : 0 < A) (hη0 : 0 < η) (hη1 : η < 1) (x : Fin m → ℝ) :
    let W : ℝ := (totalWeight L : ℝ)
    let K_lam : ℝ := Real.exp lam * Real.sinh lam / lam
    ∃ s_b : Fin m → Bool, ∀ b : Bool,
      listHybridPot L lam A (fun i => x i + signVal b * signVal (s_b i)) -
        listHybridPot L lam A x ≤
      max 1 (W * Real.log (Real.cosh lam) / lam) + 2 * W / (A * η) + K_lam * η := by
  intro W K_lam
  have hm0 : 0 < m := by omega
  have hW_pos : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  obtain ⟨y, hy_eq, hy_min⟩ := exists_minimizer_listHybridPot hm hlam hA x
  let u : Fin m → ℝ := fun i => x i - y i
  obtain ⟨p, hp, hp_eq, hp_max⟩ := exists_maximizer_conjK L hm0 lam A u
  have hpi_pos : ∀ i, 0 < p i := maximizer_pos hlam hA hp hp_max
  let H : Finset (Fin m) := Finset.univ.filter fun i => η ≤ p i
  let B : Finset (Fin m) := Hᶜ
  let T : ℝ := ∑ i ∈ B, p i
  have hH_card : (H.card : ℝ) ≤ W / η := by
    have h1 : (H.card : ℝ) * η ≤ ∑ i ∈ H, p i := by
      calc (H.card : ℝ) * η = ∑ _i ∈ H, η := by simp
        _ ≤ ∑ i ∈ H, p i := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
    have h2 : ∑ i ∈ H, p i ≤ W := by
      dsimp [W]; rw [← hp.2]; exact Finset.sum_le_univ_sum_of_nonneg fun i => hp.1 i
    rw [le_div_iff₀ hη0]; linarith
  -- Step 1: Choose heavy signs `sH` on `H` with `0 ≤ D ≤ 1` using Lemma 4 + `GreedyBalance.lean`.
  have hex_sH : ∃ sH : Fin m → ℝ, (∀ i, sH i = 1 ∨ sH i = -1) ∧
      0 ≤ ∑ i ∈ H, p i * sH i ∧ ∑ i ∈ H, p i * sH i ≤ 1 := by
    obtain ⟨d, hdL, hhead, htail⟩ := minimizer_dyadic_structure hm hlam hA hy_min hp hp_eq hp_max
    have hdm : d ≤ m := by omega
    -- Restrict weights to `H` in sorted coordinates `q k = if descPerm y k ∈ H then p (descPerm y
    -- k) else 0`
    let q : Fin m → ℝ := fun k => if descPerm y k ∈ H then p (descPerm y k) else 0
    have hq_head : ∀ k : Fin m, k.val < d → q k = (2 : ℝ) ^ k.val := by
      intro k hk
      have hpk := hhead k hk
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ k.val := one_le_pow₀ (by norm_num)
      have hmem : descPerm y k ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
      simp [q, hmem, hpk]
    have hq_tail : ∀ k : Fin m, d ≤ k.val → 0 ≤ q k ∧ q k ≤ (2 : ℝ) ^ d := by
      intro k hk
      have hpk := htail k hk
      dsimp [q]; split_ifs
      · exact hpk
      · exact ⟨le_rfl, by positivity⟩
    let sG_sorted : Fin m → Bool := greedySignsSorted q d hdm
    have habs_sorted : |∑ k : Fin m, q k * signVal (sG_sorted k)| ≤ 1 :=
      abs_sum_greedySignsSorted_le_one q d hdm hq_head hq_tail
    let s0 : Fin m → ℝ := fun i => signVal (sG_sorted ((descPerm y).symm i))
    have hs0_pm : ∀ i, s0 i = 1 ∨ s0 i = -1 := fun i => by
      dsimp [s0]; cases sG_sorted ((descPerm y).symm i) <;> simp [signVal]
    have hsum_eq : ∑ i ∈ H, p i * s0 i = ∑ k : Fin m, q k * signVal (sG_sorted k) := by
      have hfilt : ∑ k : Fin m, q k * signVal (sG_sorted k) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin m => descPerm y k ∈ H),
            p (descPerm y k) * signVal (sG_sorted k) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [q]; split_ifs <;> simp
      rw [hfilt]
      refine Finset.sum_bij (fun i _ => (descPerm y).symm i) ?_ ?_ ?_ ?_
      · intro i hi; simp [hi]
      · intro i1 _ i2 _ h; exact (descPerm y).symm.injective h
      · intro k hk
        have hmem : descPerm y k ∈ H := (Finset.mem_filter.mp hk).2
        exact ⟨descPerm y k, hmem, by simp⟩
      · intro i _; simp [s0]
    rw [← hsum_eq] at habs_sorted
    by_cases hnn : 0 ≤ ∑ i ∈ H, p i * s0 i
    · exact ⟨s0, hs0_pm, hnn, (abs_le.mp habs_sorted).2⟩
    · refine ⟨fun i => -s0 i, fun i => by rcases hs0_pm i with h | h <;> simp [h], ?_, ?_⟩
      · have hneg : ∑ i ∈ H, p i * (-s0 i) = -(∑ i ∈ H, p i * s0 i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hneg]; linarith
      · have hneg : ∑ i ∈ H, p i * (-s0 i) = -(∑ i ∈ H, p i * s0 i) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
        rw [hneg]; linarith [(abs_le.mp habs_sorted).1]
  obtain ⟨sH, hsH_pm, hD0, hD1⟩ := hex_sH
  let D := ∑ i ∈ H, p i * sH i
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ => hp.1 i
  have hT_leW : T ≤ W := by
    dsimp [W]; rw [← hp.2]; exact Finset.sum_le_univ_sum_of_nonneg fun i => hp.1 i
  have hK_lam_nn : 0 ≤ K_lam := by
    dsimp [K_lam]
    have hs0 : 0 ≤ Real.sinh lam := by
      rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -lam ≤ lam by linarith)]
    exact div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) hs0) (le_of_lt hlam)
  have hKη_nn : 0 ≤ K_lam * η := mul_nonneg hK_lam_nn (le_of_lt hη0)
  -- Common Step-2 inequality from Lemma 5
  have hstep_G : ∀ (s : Fin m → ℝ), (∀ i, s i = 1 ∨ s i = -1) → (∀ i ∈ H, s i = sH i) →
      ∀ b : ℝ, (b = 1 ∨ b = -1) →
      listHybridPot L lam A (fun i => x i + b * s i) - listHybridPot L lam A x ≤
        b * D + (if T = 0 then 0 else
          (T / lam) * Real.log (Real.cosh lam + b * ((∑ i ∈ B, p i * s i) / T) * Real.sinh lam)) +
        2 * W / (A * η) := by
    intro s hs_pm hs_H b hb
    have hG_le : listHybridPot L lam A (fun i => x i + b * s i) - listHybridPot L lam A x ≤
        conjK L lam A (fun i => u i + b * s i) - conjK L lam A u := by
      have h1 := listHybridPot_le hm hlam hA (fun i => x i + b * s i) y
      have hrew : (fun i => x i + b * s i - y i) = fun i => u i + b * s i := by
        ext i; dsimp [u]; ring
      rw [hrew] at h1; linarith only [h1, hy_eq]
    have hsplit := conjK_step_split hm0 hlam hA hp hp_eq hp_max H s hs_pm b hb
    have hD_eq : ∑ i ∈ H, p i * s i = D := Finset.sum_congr rfl fun i hi => by rw [hs_H i hi]
    have h2H_le : 2 * (H.card : ℝ) / A ≤ 2 * W / (A * η) := by
      calc 2 * (H.card : ℝ) / A ≤ 2 * (W / η) / A :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH_card
                (by norm_num)) (le_of_lt hA)
        _ = 2 * W / (A * η) := by field_simp [ne_of_gt hA, ne_of_gt hη0]
    rw [hD_eq] at hsplit
    linarith only [hG_le, hsplit, h2H_le]
  -- Helper converting `s : Fin m → ℝ` (`±1`) to `s_b : Fin m → Bool`
  have to_bool : ∀ (s : Fin m → ℝ), (∀ i, s i = 1 ∨ s i = -1) →
      ∃ s_b : Fin m → Bool, ∀ i, signVal (s_b i) = s i := fun s hs_pm =>
    ⟨fun i => decide (s i = 1), fun i => by
      by_cases h1 : s i = 1
      · simp [signVal, h1]
      · rcases hs_pm i with h | h
        · exact absurd h h1
        · simp [signVal, h]; norm_num⟩
  -- Step 3: Case split `T ≤ D` vs `D < T`
  by_cases hTD : T ≤ D
  · -- Case 1: `T ≤ D` (includes `T = 0`), set `s = -1` on `B` -> gain `b(D - T) ≤ 1`
    let s : Fin m → ℝ := fun i => if i ∈ H then sH i else -1
    have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
      dsimp [s]; split_ifs
      · exact hsH_pm i
      · exact Or.inr rfl
    obtain ⟨s_b, hs_b⟩ := to_bool s hs_pm
    refine ⟨s_b, fun b => ?_⟩
    have hb_pm : signVal b = 1 ∨ signVal b = -1 := by cases b <;> simp [signVal]
    have harg : (fun i => x i + signVal b * signVal (s_b i)) = fun i => x i + signVal b * s i := by
      ext i; rw [hs_b i]
    rw [harg]
    have hst := hstep_G s hs_pm (fun i hi => by simp [s, hi]) (signVal b) hb_pm
    have hmain : listHybridPot L lam A (fun i => x i + signVal b * s i) - listHybridPot L lam A x ≤
        signVal b * (D - T) + 2 * W / (A * η) := by
      by_cases hT0 : T = 0
      · simp only [hT0, ↓reduceIte, add_zero] at hst
        rw [hT0, sub_zero]; exact hst
      · simp only [hT0, ↓reduceIte] at hst
        have hzB : ∑ i ∈ B, p i * s i = -T := by
          dsimp [T, s]; rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hnotH : i ∉ H := Finset.mem_compl.mp hi
          simp [hnotH]
        rw [hzB, neg_div, div_self hT0] at hst
        have hlog_eq : Real.log (Real.cosh lam + signVal b * (-1) *
            Real.sinh lam) = -signVal b * lam := by
          rcases hb_pm with h1 | h1
          · rw [h1]
            have : Real.cosh lam + 1 * (-1) * Real.sinh lam = Real.exp (-lam) := by
              rw [Real.cosh_eq, Real.sinh_eq]; ring
            rw [this, Real.log_exp]; ring
          · rw [h1]
            have : Real.cosh lam + (-1) * (-1) * Real.sinh lam = Real.exp lam := by
              rw [Real.cosh_eq, Real.sinh_eq]; ring
            rw [this, Real.log_exp]; ring
        rw [hlog_eq] at hst
        have hcancel : T / lam * (-signVal b * lam) = -(signVal b * T) := by
          field_simp [ne_of_gt hlam]
        rw [hcancel] at hst
        linarith only [hst]
    have hDT_le1 : signVal b * (D - T) ≤ 1 := by
      rcases hb_pm with h1 | h1 <;> rw [h1] <;> linarith only [hD0, hD1, hT_nn, hTD]
    have hmax1 : (1 : ℝ) ≤ max 1 (W * Real.log (Real.cosh lam) / lam) := le_max_left _ _
    linarith only [hmain, hDT_le1, hmax1, hKη_nn]
  · -- Case 2: `D < T` (so `0 < T`), cancel with `zStar` via `exists_signs_near_target` +
    -- `light_cancel_bound_W`
    push Not at hTD
    have hTpos : 0 < T := by linarith only [hD0, hTD]
    have hTne : T ≠ 0 := ne_of_gt hTpos
    have hsh_pos : 0 < Real.sinh lam := by
      rw [Real.sinh_eq]; linarith [Real.exp_lt_exp.2 (show -lam < lam by linarith)]
    have hth_pos : 0 < Real.tanh lam := by
      rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos hsh_pos (Real.cosh_pos lam)
    have harg_le : lam * D / T ≤ lam := by rw [div_le_iff₀ hTpos]; nlinarith
    have harg_nn : 0 ≤ lam * D / T := div_nonneg (mul_nonneg (le_of_lt hlam) hD0) (le_of_lt hTpos)
    have hth_mono : ∀ u v : ℝ, 0 ≤ u → u ≤ v → Real.tanh u ≤ Real.tanh v := by
      intro u v _ huv
      rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
          div_le_div_iff₀ (Real.cosh_pos u) (Real.cosh_pos v)]
      have hdiff : Real.sinh v * Real.cosh u - Real.sinh u * Real.cosh v = Real.sinh (v - u) := by
        rw [Real.sinh_eq, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
        have h1 : Real.exp (v - u) = Real.exp v * Real.exp (-u) := by rw [← Real.exp_add]; rfl
        have h2 : Real.exp (-(v - u)) = Real.exp (-v) * Real.exp u := by
          rw [← Real.exp_add]
          congr 1
          ring
        rw [h1, h2]; ring
      have hsh_nn : 0 ≤ Real.sinh (v - u) := by
        rw [Real.sinh_eq]; linarith [Real.exp_le_exp.2 (show -(v - u) ≤ v - u by linarith)]
      linarith
    have hth_nn : 0 ≤ Real.tanh (lam * D / T) := by
      have := hth_mono 0 (lam * D / T) le_rfl harg_nn; simpa using this
    have hth_le : Real.tanh (lam * D / T) ≤ Real.tanh lam := hth_mono _ _ harg_nn harg_le
    let zStar : ℝ := -T * (Real.tanh (lam * D / T) / Real.tanh lam)
    have hz1 : -T ≤ zStar := by
      have hrat : Real.tanh (lam * D / T) / Real.tanh lam ≤ 1 := (div_le_one hth_pos).2 hth_le
      dsimp [zStar]; nlinarith
    have hz2 : zStar ≤ T := by
      have hrat : 0 ≤ Real.tanh (lam * D / T) / Real.tanh lam :=
          div_nonneg hth_nn (le_of_lt hth_pos)
      dsimp [zStar]; nlinarith
    have hwB_le : ∀ i ∈ B, p i ≤ η := fun i hi => by
      have hnotH : i ∉ H := Finset.mem_compl.mp hi
      simp only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotH
      exact le_of_lt hnotH
    obtain ⟨sB, hsB_pm, hdist_z⟩ :=
      exists_signs_near_target B p (le_of_lt hη0) (fun i _ => hp.1 i) hwB_le zStar hz1 hz2
    let s : Fin m → ℝ := fun i => if i ∈ H then sH i else sB i
    have hs_pm : ∀ i, s i = 1 ∨ s i = -1 := fun i => by
      dsimp [s]; split_ifs
      · exact hsH_pm i
      · exact hsB_pm i
    obtain ⟨s_b, hs_b⟩ := to_bool s hs_pm
    refine ⟨s_b, fun b => ?_⟩
    have hb_pm : signVal b = 1 ∨ signVal b = -1 := by cases b <;> simp [signVal]
    have harg : (fun i => x i + signVal b * signVal (s_b i)) = fun i => x i + signVal b * s i := by
      ext i; rw [hs_b i]
    rw [harg]
    let z := ∑ i ∈ B, p i * s i
    have hz_eq_sB : z = ∑ i ∈ B, p i * sB i := Finset.sum_congr rfl fun i hi => by
      simp [s, Finset.mem_compl.mp hi]
    rw [← hz_eq_sB] at hdist_z
    have hz_bounds : |z| ≤ T := by
      dsimp [z, T]
      calc |∑ i ∈ B, p i * s i| ≤ ∑ i ∈ B, |p i * s i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ B, p i := Finset.sum_congr rfl fun i _ => by
            rw [abs_mul, abs_of_nonneg (hp.1 i)]
            rcases hs_pm i with h | h <;> simp [h]
    have hst := hstep_G s hs_pm (fun i hi => by simp [s, hi]) (signVal b) hb_pm
    simp only [hTne, ↓reduceIte] at hst
    have hfb := light_cancel_bound_W hlam hD0 (le_of_lt hTD) hTpos hT_leW hz_bounds hdist_z
        (signVal b) hb_pm
    have hmax2 : (W / lam) * Real.log (Real.cosh lam) ≤ max 1 (W *
        Real.log (Real.cosh lam) / lam) := by
      have : (W / lam) * Real.log (Real.cosh lam) = W * Real.log (Real.cosh lam) / lam := by ring
      rw [this]; exact le_max_right _ _
    have hK_def : K_lam = Real.exp lam * Real.sinh lam / lam := rfl
    linarith only [hst, hfb, hmax2, hK_def]

end FeedbackListDecoding
