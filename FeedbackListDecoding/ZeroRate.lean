module

public import FeedbackListDecoding.RandomNoise

/-!
# Zero-rate minimax exponent for fixed list size

The last assertion of the second theorem in `G3` follows by taking logarithms in the
two finite-blocklength bounds of `RandomNoise`. Here the criterion is worst-case
miss probability over messages. The exponent is in nats per channel use.
-/

@[expose] public section

namespace FeedbackListDecoding

/-- Infimum of achievable uniform upper bounds on the conditional miss probabilities.
For positive message counts this is the infimum over codes of the maximum over messages. -/
noncomputable def minimaxListError (L m n : ℕ) (p : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ (s : FeedbackStrategy m) (d : ListDecoder m),
    (∀ y, y.length = n → (d y).card ≤ L) ∧ ∀ i, bscMissProb (N := n) s d p i ≤ r}

/-- Common base of the two exponential bounds. -/
noncomputable def listErrorBase (L : ℕ) (p : ℝ) : ℝ :=
  p ^ optRadius L * (1 - p) ^ (1 - optRadius L) +
    p ^ (1 - optRadius L) * (1 - p) ^ optRadius L

lemma minimaxListError_bounds {L m n : ℕ} (hL : 1 ≤ L) (hm : totalWeight L ≤ m)
    (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    let W := (totalWeight L : ℝ)
    (1 / W) * Real.exp (-2 * bscTheta p * (Real.sqrt (W * n) + 1)) *
        listErrorBase L p ^ n ≤ minimaxListError L m n p ∧
    minimaxListError L m n p ≤
      Real.exp (bscTheta p * Real.sqrt (2 * n * Real.log m)) * listErrorBase L p ^ n := by
  intro W
  have hsize : L + 1 ≤ m := by
    have hpow : L + 1 < 2 ^ (L + 1) := Nat.lt_two_pow_self
    unfold totalWeight at hm
    omega
  let S := {r : ℝ | ∃ (s : FeedbackStrategy m) (d : ListDecoder m),
    (∀ y, y.length = n → (d y).card ≤ L) ∧ ∀ i, bscMissProb (N := n) s d p i ≤ r}
  have hmem : Real.exp (bscTheta p * Real.sqrt (2 * n * Real.log m)) *
      listErrorBase L p ^ n ∈ S := by
    let s := universalBscStrategy L hsize n
    exact ⟨s, minMismatchListDecoder s L, fun y _ => card_minMismatchListDecoder_le s L y,
      fun i => bsc_list_decoding_achievability hL hsize hn hp0 hp i⟩
  have hlower : ∀ r ∈ S, (1 / W) * Real.exp (-2 * bscTheta p * (Real.sqrt (W * n) + 1)) *
      listErrorBase L p ^ n ≤ r := by
    rintro r ⟨s, d, hd, hr⟩
    obtain ⟨i, hi⟩ := bsc_list_decoding_converse hm hp0 hp s d hd
    exact hi.trans (hr i)
  exact ⟨le_csInf ⟨_, hmem⟩ hlower, csInf_le ⟨_, hlower⟩ hmem⟩

/-- Converting the multiplicative prefactors to additive errors in the exponent. -/
lemma minimaxListError_log_bounds {L m n : ℕ} (hL : 1 ≤ L) (hm : totalWeight L ≤ m)
    (hn : 1 ≤ n) {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    let W := (totalWeight L : ℝ)
    let θ := bscTheta p
    bscExponent L p - θ * Real.sqrt (2 * (Real.log m / n)) ≤
        -Real.log (minimaxListError L m n p) / n ∧
    -Real.log (minimaxListError L m n p) / n ≤
      bscExponent L p + (Real.log W + 2 * θ) / n + 2 * θ * Real.sqrt (W / n) := by
  intro W θ
  have hW : 0 < W := Nat.cast_pos.2 (totalWeight_pos L)
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hbase : 0 < listErrorBase L p := by
    have hq : 0 < 1 - p := by linarith
    unfold listErrorBase
    positivity
  have hsqrt (x : ℝ) : Real.sqrt (x * n) = Real.sqrt (x / n) * n := by
    rw [show x * n = (n : ℝ) ^ 2 * (x / n) by field_simp,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hn'.le, mul_comm]
  obtain ⟨hl, hu⟩ := minimaxListError_bounds hL hm hn hp0 hp
  have hl' : 0 < (1 / W) * Real.exp (-2 * θ * (Real.sqrt (W * n) + 1)) *
      listErrorBase L p ^ n := by positivity
  have h1 := Real.log_le_log (lt_of_lt_of_le hl' hl) hu
  have h2 := Real.log_le_log hl' hl
  have hE : bscExponent L p = -Real.log (listErrorBase L p) := rfl
  rw [hE]
  change Real.log (minimaxListError L m n p) ≤
    Real.log (Real.exp (θ * Real.sqrt (2 * n * Real.log m)) * listErrorBase L p ^ n) at h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_pow,
    show 2 * (n : ℝ) * Real.log m = 2 * Real.log m * n by ring,
    hsqrt, mul_div_assoc] at h1
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_pow, one_div, Real.log_inv, hsqrt] at h2
  constructor
  · rw [le_div_iff₀ hn']
    linarith only [h1]
  · rw [div_le_iff₀ hn']
    field_simp [hn'.ne']
    nlinarith only [h2, hn']

/-- The minimax exponent for every subexponential message sequence with $m_n\ge W_L$. -/
theorem exact_zero_rate_list_exponent {L : ℕ} (hL : 1 ≤ L) {p : ℝ}
    (hp0 : 0 < p) (hp : p < 1 / 2) {m : ℕ → ℕ} (hm : ∀ n, totalWeight L ≤ m n)
    (hrate : Filter.Tendsto (fun n => Real.log (m n) / (n : ℝ)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => -Real.log (minimaxListError L (m n) n p) / (n : ℝ))
      Filter.atTop (nhds (bscExponent L p)) := by
  let W := (totalWeight L : ℝ)
  let θ := bscTheta p
  have hzero (c : ℝ) :
      Filter.Tendsto (fun n : ℕ => c / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlow := (tendsto_const_nhds (x := bscExponent L p)).sub
    ((hrate.const_mul 2).sqrt.const_mul θ)
  have hhigh := ((tendsto_const_nhds (x := bscExponent L p)).add
    (hzero (Real.log W + 2 * θ))).add ((hzero W).sqrt.const_mul (2 * θ))
  simp only [mul_zero, Real.sqrt_zero, sub_zero, add_zero] at hlow hhigh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (minimaxListError_log_bounds hL (hm n) hn hp0 hp).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact (minimaxListError_log_bounds hL (hm n) hn hp0 hp).2

end FeedbackListDecoding
