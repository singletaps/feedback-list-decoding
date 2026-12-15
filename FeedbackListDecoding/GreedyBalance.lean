module

public import FeedbackListDecoding.Defs

/-!
# Two-Stage Dyadic Greedy Sign Balancing

Given sorted weights `p : Fin m → ℝ` with a peeled dyadic head
`p j = 2^j` for `j < d` and a bounded tail `0 ≤ p j ≤ 2^d` for `j ≥ d`,
the two-stage greedy algorithm:
1. processes the tail `j = d, ..., m - 1`, maintaining partial sum `|z| ≤ 2^d`,
2. processes the head in reverse `j = d - 1, ..., 0`, halving the bound from
   `2^(j+1)` to `2^j` at each step,

producing signs `s : Fin m → Bool` with `|∑ j, p j * signVal (s j)| ≤ 1`.
-/

@[expose] public section

namespace FeedbackListDecoding

/-- Single greedy sign step: add `+a` if `z ≤ 0`, else `-a`. -/
noncomputable def greedyBit (z : ℝ) : Bool :=
  decide (z ≤ 0)

lemma greedy_tail_step {z a M : ℝ} (hz : |z| ≤ M) (ha0 : 0 ≤ a) (haM : a ≤ M) :
    |z + a * signVal (greedyBit z)| ≤ M := by
  unfold greedyBit
  by_cases h : z ≤ 0
  · simp only [h, decide_true, signVal_true, mul_one]
    rw [abs_le] at hz ⊢
    constructor <;> linarith
  · push Not at h
    simp only [show ¬ z ≤ 0 by linarith, decide_false, signVal_false, mul_neg, mul_one]
    rw [abs_le] at hz ⊢
    constructor <;> linarith

lemma greedy_head_step {z M : ℝ} (hz : |z| ≤ 2 * M) :
    |z + M * signVal (greedyBit z)| ≤ M := by
  unfold greedyBit
  by_cases h : z ≤ 0
  · simp only [h, decide_true, signVal_true, mul_one]
    rw [abs_le] at hz ⊢
    constructor <;> linarith
  · push Not at h
    simp only [show ¬ z ≤ 0 by linarith, decide_false, signVal_false, mul_neg, mul_one]
    rw [abs_le] at hz ⊢
    constructor <;> linarith

/-- Process a list of `(index, weight)` pairs greedily, accumulating running sum
`z` and building a sign assignment `s : Fin m → Bool`. -/
noncomputable def greedyFold {m : ℕ} :
    List (Fin m × ℝ) → ℝ × (Fin m → Bool) → ℝ × (Fin m → Bool)
  | [], acc => acc
  | (i, a) :: rest, (z, s) =>
    let b := greedyBit z
    greedyFold rest (z + a * signVal b, Function.update s i b)

lemma greedyFold_sum_eq {m : ℕ} :
    ∀ (xs : List (Fin m × ℝ)) (z : ℝ) (s : Fin m → Bool),
      (xs.map Prod.fst).Nodup →
      (greedyFold xs (z, s)).1 =
        z + (xs.map fun ia => ia.2 * signVal ((greedyFold xs (z, s)).2 ia.1)).sum
  | [], z, s, _ => by simp [greedyFold]
  | (i, a) :: rest, z, s, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot : i ∉ rest.map Prod.fst := hnd.1
    have hnd_rest : (rest.map Prod.fst).Nodup := hnd.2
    unfold greedyFold
    set b := greedyBit z
    set s1 := Function.update s i b
    have hpres : ∀ (ys : List (Fin m × ℝ)) (z0 : ℝ) (s0 : Fin m → Bool),
        i ∉ ys.map Prod.fst → (greedyFold ys (z0, s0)).2 i = s0 i := by
      intro ys
      induction ys with
      | nil => intro _ _ _; rfl
      | cons hd tl ih =>
        intro z0 s0 hni
        simp only [List.map_cons, List.mem_cons, not_or] at hni
        unfold greedyFold
        rw [ih _ _ hni.2]
        exact Function.update_of_ne hni.1 _ _
    have hi_val : (greedyFold rest (z + a * signVal b, s1)).2 i = b := by
      rw [hpres rest _ s1 hnot]
      simp [s1]
    have ih := greedyFold_sum_eq rest (z + a * signVal b) s1 hnd_rest
    rw [ih, List.map_cons, List.sum_cons, hi_val]
    ring

lemma greedyFold_tail_bound {m : ℕ} (M : ℝ) :
    ∀ (xs : List (Fin m × ℝ)) (z : ℝ) (s : Fin m → Bool),
      |z| ≤ M →
      (∀ ia ∈ xs, 0 ≤ ia.2 ∧ ia.2 ≤ M) →
      |(greedyFold xs (z, s)).1| ≤ M
  | [], z, s, hz, _ => by simpa [greedyFold] using hz
  | (i, a) :: rest, z, s, hz, hxs => by
    unfold greedyFold
    have ha := hxs (i, a) List.mem_cons_self
    have hz' := greedy_tail_step hz ha.1 ha.2
    exact greedyFold_tail_bound M rest _ _ hz' fun ia hia =>
      hxs ia (List.mem_cons_of_mem _ hia)

/-- Reverse head list `[(d-1, 2^(d-1)), ..., (0, 2^0)]` for `d ≤ m`. -/
noncomputable def dyadicHeadList {m : ℕ} (p : Fin m → ℝ) :
    (d : ℕ) → d ≤ m → List (Fin m × ℝ)
  | 0, _ => []
  | k + 1, hk =>
    (⟨k, by omega⟩, p ⟨k, by omega⟩) :: dyadicHeadList p k (by omega)

lemma greedyFold_head_bound {m : ℕ} (p : Fin m → ℝ) :
    ∀ (d : ℕ) (hd : d ≤ m) (z : ℝ) (s : Fin m → Bool),
      |z| ≤ (2 : ℝ) ^ d →
      (∀ j : Fin m, j.val < d → p j = (2 : ℝ) ^ j.val) →
      |(greedyFold (dyadicHeadList p d hd) (z, s)).1| ≤ 1
  | 0, _, z, s, hz, _ => by
    simpa [dyadicHeadList, greedyFold] using hz
  | k + 1, hk, z, s, hz, hp => by
    unfold dyadicHeadList greedyFold
    have hpk : p ⟨k, by omega⟩ = (2 : ℝ) ^ k := by
      simpa using hp ⟨k, by omega⟩ (Nat.lt_succ_self k)
    rw [hpk]
    have h2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
    rw [h2] at hz
    have hz' : |z + (2 : ℝ) ^ k * signVal (greedyBit z)| ≤ (2 : ℝ) ^ k :=
      greedy_head_step hz
    exact greedyFold_head_bound p k (by omega) _ _ hz' fun j hj => hp j (by omega)

/-- Tail list `[(d, p d), ..., (m-1, p (m-1))]`. -/
noncomputable def tailList {m : ℕ} (p : Fin m → ℝ) (d : ℕ) : List (Fin m × ℝ) :=
  ((List.finRange m).filter fun j => d ≤ j.val).map fun j => (j, p j)

/-- Full 2-stage ordered list: tail first, then dyadic head in reverse. -/
noncomputable def twoStageList {m : ℕ} (p : Fin m → ℝ) (d : ℕ) (hd : d ≤ m) :
    List (Fin m × ℝ) :=
  tailList p d ++ dyadicHeadList p d hd

lemma greedyFold_append {m : ℕ} (xs ys : List (Fin m × ℝ)) (acc : ℝ × (Fin m → Bool)) :
    greedyFold (xs ++ ys) acc = greedyFold ys (greedyFold xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    rcases acc with ⟨z, s⟩
    rcases x with ⟨i, a⟩
    simpa [greedyFold] using ih _

lemma dyadicHeadList_fst {m : ℕ} (p : Fin m → ℝ) :
    ∀ (d : ℕ) (hd : d ≤ m),
      ((dyadicHeadList p d hd).map Prod.fst).Nodup ∧
      ∀ j : Fin m, j ∈ (dyadicHeadList p d hd).map Prod.fst ↔ j.val < d
  | 0, _ => by simp [dyadicHeadList]
  | k + 1, hk => by
    have ih := dyadicHeadList_fst p k (by omega)
    constructor
    · simp only [dyadicHeadList, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih.1⟩
      intro hmem
      have hlt : k < k := (ih.2 ⟨k, by omega⟩).1 hmem
      omega
    · intro j
      simp only [dyadicHeadList, List.map_cons, List.mem_cons, ih.2]
      constructor
      · rintro (h | hlt)
        · have : j.val = k := congrArg Fin.val h; omega
        · omega
      · intro hlt
        by_cases hjk : j.val = k
        · left; exact Fin.ext hjk
        · right; omega

lemma twoStageList_fst_nodup_and_mem {m : ℕ} (p : Fin m → ℝ) (d : ℕ) (hd : d ≤ m) :
    ((twoStageList p d hd).map Prod.fst).Nodup ∧
    ∀ j : Fin m, j ∈ (twoStageList p d hd).map Prod.fst := by
  have hhead := dyadicHeadList_fst p d hd
  have htail_map : (tailList p d).map Prod.fst = (List.finRange m).filter fun j => d ≤ j.val := by
    unfold tailList
    rw [List.map_map]
    simp [Function.comp_def]
  have htail_nd : ((tailList p d).map Prod.fst).Nodup := by
    rw [htail_map]
    exact (List.nodup_finRange m).filter _
  constructor
  · unfold twoStageList
    rw [List.map_append, List.nodup_append]
    refine ⟨htail_nd, hhead.1, ?_⟩
    intro a ha b hb hab
    subst hab
    rw [htail_map, List.mem_filter] at ha
    have hlt := (hhead.2 a).1 hb
    have hge : d ≤ a.val := by simpa using ha.2
    omega
  · intro j
    unfold twoStageList
    rw [List.map_append, List.mem_append, htail_map, List.mem_filter, hhead.2]
    by_cases h : j.val < d
    · right; exact h
    · left; exact ⟨List.mem_finRange j, by simpa using Nat.le_of_not_lt h⟩

lemma twoStageList_snd_eq {m : ℕ} (p : Fin m → ℝ) (d : ℕ) (hd : d ≤ m) :
    ∀ ia ∈ twoStageList p d hd, ia.2 = p ia.1 := by
  intro ia hia
  unfold twoStageList at hia
  rw [List.mem_append] at hia
  rcases hia with ht | hh
  · unfold tailList at ht
    rw [List.mem_map] at ht
    rcases ht with ⟨j, _, rfl⟩
    rfl
  · have haux : ∀ (k : ℕ) (hk : k ≤ m), ∀ xy ∈ dyadicHeadList p k hk, xy.2 = p xy.1 := by
      intro k
      induction k with
      | zero => intro _ _ h; simp [dyadicHeadList] at h
      | succ k ih =>
        intro hk xy hxy
        simp only [dyadicHeadList, List.mem_cons] at hxy
        rcases hxy with rfl | hmem
        · rfl
        · exact ih (by omega) xy hmem
    exact haux d hd ia hh

/-- Explicit deterministic 2-stage greedy sign assignment on sorted coordinates `Fin m`. -/
noncomputable def greedySignsSorted {m : ℕ} (p : Fin m → ℝ) (d : ℕ) (hd : d ≤ m) :
    Fin m → Bool :=
  (greedyFold (twoStageList p d hd) (0, fun _ => true)).2

/-- **Lemma (Two-stage dyadic greedy balancing).**
If `p j = 2^j` for `j < d` and `0 ≤ p j ≤ 2^d` for `j ≥ d`, then
`|∑ j, p j * signVal (greedySignsSorted p d hd j)| ≤ 1`. -/
theorem abs_sum_greedySignsSorted_le_one {m : ℕ} (p : Fin m → ℝ) (d : ℕ) (hd : d ≤ m)
    (hhead : ∀ j : Fin m, j.val < d → p j = (2 : ℝ) ^ j.val)
    (htail : ∀ j : Fin m, d ≤ j.val → 0 ≤ p j ∧ p j ≤ (2 : ℝ) ^ d) :
    |∑ j : Fin m, p j * signVal (greedySignsSorted p d hd j)| ≤ 1 := by
  set xs := twoStageList p d hd
  have hnd := twoStageList_fst_nodup_and_mem p d hd
  have hsum_fold := greedyFold_sum_eq xs 0 (fun _ => true) hnd.1
  have hsum_eq :
      ∑ j : Fin m, p j * signVal (greedySignsSorted p d hd j) =
        (greedyFold xs (0, fun _ => true)).1 := by
    rw [hsum_fold, zero_add]
    have hmap :
        (xs.map fun ia => ia.2 * signVal (greedySignsSorted p d hd ia.1)) =
        (xs.map Prod.fst).map fun j => p j * signVal (greedySignsSorted p d hd j) := by
      rw [List.map_map]
      refine List.map_congr_left fun ia hia => ?_
      simp [twoStageList_snd_eq p d hd ia hia]
    change ∑ j : Fin m, p j * signVal (greedySignsSorted p d hd j) =
      (xs.map fun ia => ia.2 * signVal (greedySignsSorted p d hd ia.1)).sum
    rw [hmap]
    have htofin : (xs.map Prod.fst).toFinset = (Finset.univ : Finset (Fin m)) := by
      ext j
      simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
      exact hnd.2 j
    rw [← htofin, List.sum_toFinset _ hnd.1]
  rw [hsum_eq]
  unfold xs twoStageList
  rw [greedyFold_append]
  set mid := greedyFold (tailList p d) (0, fun _ => true)
  have hmid_bound : |mid.1| ≤ (2 : ℝ) ^ d := by
    refine greedyFold_tail_bound ((2 : ℝ) ^ d) (tailList p d) 0 (fun _ => true)
      (by simp) ?_
    intro ia hia
    unfold tailList at hia
    rw [List.mem_map] at hia
    rcases hia with ⟨j, hj, rfl⟩
    rw [List.mem_filter] at hj
    exact htail j (by simpa using hj.2)
  exact greedyFold_head_bound p d hd mid.1 mid.2 hmid_bound hhead

end FeedbackListDecoding
