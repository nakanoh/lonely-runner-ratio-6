module

public import Ratio.AnalyticPoly
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! Real exponential bounds for the floor of the delay parameter. -/

@[expose] public section
noncomputable section
namespace Ratio.Analytic
open Real

theorem lower_log_ten : 23 / 10 ≤ log 10 := by
  rw [Real.log_ten_eq]
  linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]

theorem upper_log_ten : log 10 ≤ 231 / 100 := by
  rw [Real.log_ten_eq]
  linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]

theorem lower_log_thousand : 69 / 10 ≤ log 1000 := by
  rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, log_pow]
  norm_num
  linarith [lower_log_ten]

theorem upper_log_thousand : log 1000 ≤ 693 / 100 := by
  rw [show (1000 : ℝ) = 10 ^ 3 by norm_num, log_pow]
  norm_num
  linarith [upper_log_ten]

theorem lower_log_ten_thousand : 92 / 10 ≤ log 10000 := by
  rw [show (10000 : ℝ) = 10 ^ 4 by norm_num, log_pow]
  norm_num
  linarith [lower_log_ten]

theorem upper_log_ten_thousand : log 10000 ≤ 924 / 100 := by
  rw [show (10000 : ℝ) = 10 ^ 4 by norm_num, log_pow]
  norm_num
  linarith [upper_log_ten]

theorem log_lower {x : ℝ} (h : 0 ≤ x) : x - x^2/2 ≤ log (1+x) := by
  apply le_trans _ (le_log_one_add_of_nonneg h)
  rw [le_div_iff₀ (by positivity)]
  linarith [pow_nonneg h 3]

/-- Scale both affine factors by the same square root, using the tangent
bound for the logarithm of that square root. -/
theorem loss_bound {k k₀ U B s b : ℝ}
    (hk₀ : 0 < k₀) (hk : k₀ ≤ k) (h₂ : 2 ≤ log k₀) (hu : log k₀ ≤ U)
    (hB : 0 ≤ B) (hs : 0 ≤ s)
    (h : (19*U/4+B) * (2+(U+s)/2) ≤ b*k₀) :
    ((19*log k/4+B)/k) * (2+(log k+s)/2) ≤ b := by
  have hk' := hk₀.trans_le hk
  let r := √(k/k₀)
  have hr : 1 ≤ r := by
    simpa only [sqrt_one] using
      sqrt_le_sqrt ((one_le_div hk₀).mpr hk)
  have hr' : 0 < r := zero_lt_one.trans_le hr
  have hL : log k ≤ U*r := by
    have ht := log_le_sub_one_of_pos hr'
    unfold r at ht ⊢
    rw [log_sqrt (by positivity), log_div hk'.ne' hk₀.ne'] at ht
    nlinarith [show 1 ≤ √(k/k₀) from hr]
  have hL₀ : 0 ≤ log k := le_trans (by linarith) (log_le_log hk₀ hk)
  have h₁ : 19*log k/4+B ≤ (19*U/4+B)*r := by nlinarith
  have h₃ : 2+(log k+s)/2 ≤ (2+(U+s)/2)*r := by nlinarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hk']
  calc
    _ ≤ ((19*U/4+B)*r) * ((2+(U+s)/2)*r) :=
      mul_le_mul h₁ h₃ (by positivity) (by linarith)
    _ = (19*U/4+B) * (2+(U+s)/2) * r^2 := by ring
    _ ≤ b*k₀*r^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
    _ = b*k := by
      unfold r
      rw [sq_sqrt (by positivity)]
      field_simp

/-- The integer floor loses at most one additional time step. -/
theorem delay_log {k K a s b : ℝ} {h : ℕ} (hk : 0 < k) (hK : 0 < K)
    (ha : a*K = log k + s) (h₂ : 2 ≤ a*k) (hh : a*k ≤ (h:ℝ) + 1)
    (hloss : (K/k) * (2+(log k+s)/2) ≤ b) :
    log k + (s-b) ≤ ((h:ℝ)-1)*log (1+K/k) := by
  have hq : 0 < K/k := by positivity
  calc
    _ ≤ (a*k-2)*(K/k - (K/k)^2/2) := by
      have hm : (a*k-2)*(K/k - (K/k)^2/2) =
          log k + s - (K/k) * (2+(log k+s)/2) + (K/k)^2 := by
        rw [← ha]
        field_simp
        ring
      rw [hm]
      linarith [sq_nonneg (K/k)]
    _ ≤ (a*k-2)*log (1+K/k) :=
      mul_le_mul_of_nonneg_left (log_lower hq.le) (sub_nonneg.mpr h₂)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith)
      (log_nonneg (by linarith))

/-- Upper bound on the discarded geometric tail. -/
def tail (q : ℝ) (h : ℕ) := q * (q⁻¹)^h / (q-1)

theorem tail_pos {q : ℝ} (hq : 1 < q) (h : ℕ) : 0 < tail q h := by
  have hq' : 0 < q := zero_lt_one.trans hq
  have hq'' : 0 < q-1 := sub_pos.mpr hq
  unfold tail
  positivity

theorem tail_bound {k K q z : ℝ} {h : ℕ} (hk : 0 < k) (hK : 0 < K)
    (hq : q = 1+K/k) (hz : 0 ≤ z)
    (hp : log k + z ≤ ((h:ℝ)-1)*log q) :
    (1+z+z^2/2) * (K * tail q h) ≤ 1 := by
  have hq' : 1 < q := by rw [hq]; exact lt_add_of_pos_right _ (by positivity)
  have hq₀ : 0 < q := zero_lt_one.trans hq'
  have htail := tail_pos hq' h
  have hd : q-1 = K/k := by rw [hq]; ring
  calc
    _ ≤ exp z * (K * tail q h) :=
      mul_le_mul_of_nonneg_right (quadratic_le_exp_of_nonneg hz) (by positivity)
    _ = exp (log k + z - ((h:ℝ)-1)*log q) := by
      rw [exp_sub, exp_add, exp_log hk, sub_mul, one_mul, exp_sub,
        exp_nat_mul, exp_log hq₀]
      unfold tail
      rw [hd, inv_pow]
      field_simp
    _ ≤ 1 := exp_le_one_iff.mpr (sub_nonpos.mpr hp)

/-- Continuous and integer delay data needed by the discrete comparison. -/
def Parameters (k q : ℝ) : Prop :=
  1 < q ∧ ∃ (a : ℝ) (h : ℕ), 0 ≤ 4/19 - a ∧ 4/19 - a ≤ 1/40 ∧
    1 ≤ h ∧ (h:ℝ) ≤ a*k ∧ tail q h < F a 1

/-- A sufficient test for any row with nonnegative exponential argument. -/
theorem parameters {k k₀ L U B s b : ℝ} (h₀ : 1000 ≤ k₀) (hk : k₀ ≤ k)
    (hL : L ≤ log k₀) (hU : log k₀ ≤ U) (h₂ : 2 ≤ L)
    (hB : 0 ≤ B) (hs : 0 ≤ s) (hb : 0 ≤ s-b)
    (hd : 0 ≤ 4/19*B-s) (hD : 4/19*B-s ≤ (19*L/4+B)/40)
    (hloss : (19*U/4+B) * (2+(U+s)/2) ≤ b*k₀)
    (htest : 1 < (1+(s-b)+(s-b)^2/2) *
      ((721/12380495)*(19*L/4+B)+(4/5)*(4/19*B-s))) :
    Parameters k (1+(19*log k/4+B)/k) := by
  let K := 19*log k/4+B
  let q := 1+K/k
  let a := (log k+s)/K
  have hk₀ : 0 < k₀ := by linarith
  have hk' := hk₀.trans_le hk
  have hlog := hL.trans (log_le_log hk₀ hk)
  have hK' : 19*L/4+B ≤ K := by unfold K; linarith
  have hK : 0 < K := by linarith
  have hq : 1 < q := lt_add_of_pos_right _ (by positivity)
  have ha : a*K = log k+s := div_mul_cancel₀ _ hK.ne'
  have hu : (4/19-a)*K = 4/19*B-s := by
    rw [sub_mul, ha]
    unfold K
    ring
  have hu₀ : 0 ≤ 4/19-a := nonneg_of_mul_nonneg_left (hu.symm ▸ hd) hK
  have hu₁ : 4/19-a ≤ 1/40 := by
    apply le_of_mul_le_mul_right _ hK
    rw [hu]
    linarith
  have hak : 2 ≤ a*k := by
    have ha' : 1/10 ≤ a := by linarith
    nlinarith
  let h := ⌊a*k⌋₊
  refine ⟨hq, a, h, hu₀, hu₁, Nat.le_floor (by norm_num; linarith),
    Nat.floor_le (by linarith), ?_⟩
  have hdecr := delay_log (h := h) hk' hK ha hak
    (Nat.lt_floor_add_one (a*k)).le
    (loss_bound hk₀ hk (h₂.trans hL) hU hB hs hloss)
  have htail := tail_bound (q := q) hk' hK rfl hb hdecr
  have hfinal := (endpoints hu₀ hu₁).2.2.2.2
  have hvalue : (721/12380495)*(19*L/4+B)+(4/5)*(4/19*B-s) ≤ K * F a 1 := by
    rw [← hu]
    linarith [mul_le_mul_of_nonneg_left hfinal hK.le]
  apply lt_of_mul_lt_mul_left _ hK.le
  have hz : 0 ≤ 1+(s-b)+(s-b)^2/2 := by positivity
  apply lt_of_mul_lt_mul_left _ hz
  exact htail.trans_lt (htest.trans_le (mul_le_mul_of_nonneg_left hvalue hz))

theorem params7 {k : ℝ} (hk : 1000 ≤ k) :
    Parameters k (1+(19*log k/4+7)/k) := by
  exact parameters (s := 1/2) (b := 6/25)
    le_rfl hk lower_log_thousand upper_log_thousand
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem params6 {k : ℝ} (hk : 10000 ≤ k) :
    Parameters k (1+(19*log k/4+6)/k) := by
  exact parameters (s := 1/4) (b := 9/250)
    (by norm_num) hk lower_log_ten_thousand upper_log_ten_thousand
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Ratio.Analytic
