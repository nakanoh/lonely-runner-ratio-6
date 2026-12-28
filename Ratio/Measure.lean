module
public import Ratio.Base
public import Ratio.MeasureComponents

@[expose] public section
noncomputable section

namespace Ratio
open Set MeasureTheory

namespace Removal

variable {k : ℕ} {q : ℝ} {v : ℕ → ℝ}

theorem speed_mono (hq : 1 < q) (hv : ∀ i < k, 0 < v i)
    (hr : ∀ i, i+1 < k → q * v i ≤ v (i+1)) {i : ℕ} (hi : i < k) :
    v 0 ≤ v i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    have hi' := Nat.lt_of_succ_lt hi
    exact (ih hi').trans ((le_mul_of_one_le_left (hv _ hi').le hq.le).trans (hr i hi))

theorem speed_gap (hq : 1 < q) (hr : ∀ i, i+1 < k → q * v i ≤ v (i+1))
    {i l : ℕ} (hi : i < k) (hl : l ≤ i) :
    v l ≤ (q⁻¹) ^ (i-l) * v i := by
  have hq' : 0 < q := by linarith
  induction i, hl using Nat.le_induction with
  | base => simp
  | succ i h ih =>
    rw [Nat.succ_sub h, pow_succ, mul_assoc]
    exact (ih (Nat.lt_of_succ_lt hi)).trans
      (mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ hq').mpr (hr i hi)) (by positivity))

/-- The additive adjustment is constant in the window length. -/
def adjust (k : ℕ) (v : ℕ → ℝ) (p : ℝ) : ℝ :=
  (2*(k:ℝ)+1) * ((1-p)/v 0)

theorem cost_bound (hq : 1 < q) (hv : ∀ i < k, 0 < v i)
    (hr : ∀ i, i+1 < k → q * v i ≤ v (i+1))
    {p T : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hT : 0 ≤ T)
    {i j : ℕ} (hi : i < k) (hj : j ≤ i) :
    (T * ∑ l ∈ Finset.range j, v l + 2 * (j:ℝ) + 1) * (p*(1-p)/v i) ≤
      T * (p*(1-p) * ∑ l ∈ Finset.range j, (q⁻¹)^(i-l)) + p * adjust k v p := by
  have hvi := hv i hi
  have hv0 := hv 0 (Nat.zero_le i |>.trans_lt hi)
  have hp0 := sub_nonneg.mpr hp'
  have hsum : (∑ l ∈ Finset.range j, v l) / v i ≤
      ∑ l ∈ Finset.range j, (q⁻¹)^(i-l) := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum (fun l hl => (div_le_iff₀ hvi).mpr
      (speed_gap hq hr hi ((Finset.mem_range.mp hl).le.trans hj)))
  have hrem : (2*(j:ℝ)+1) * ((1-p)/v i) ≤ adjust k v p := by
    unfold adjust
    have hmk : (j:ℝ) ≤ k := by exact_mod_cast hj.trans hi.le
    have hm := speed_mono hq hv hr hi
    gcongr
  calc
    _ = T * (p*(1-p) * ((∑ l ∈ Finset.range j, v l) / v i)) +
        p * ((2*(j:ℝ)+1) * ((1-p)/v i)) := by ring
    _ ≤ _ := by gcongr

/-- Comparison by ratios. The previous ratio dominates every delayed prefix
ratio and is itself at least T, which controls the additive error. -/
theorem compare_window (S f : ℕ → ℝ) {p T : ℝ} (hp : 0 ≤ p) (hT : 0 ≤ T)
    (hS : T ≤ S 0) (hf : f 0 = 1) (hfpos : ∀ i ≤ k, 0 < f i)
    (step : ∀ i < k, ∃ j ≤ i, ∃ e : ℝ, 0 ≤ e ∧
      f (i+1) ≤ f i - p * f j - e ∧ S i - S (i+1) ≤ p * S j + T*e) :
    T * f k ≤ S k := by
  have ratio : ∀ i ≤ k, T ≤ S i / f i ∧ ∀ j ≤ i, S j / f j ≤ S i / f i := by
    intro i hi
    induction i with
    | zero =>
      refine ⟨by simpa [hf] using hS, ?_⟩
      intro j hj
      rw [Nat.eq_zero_of_le_zero hj]
    | succ i ih =>
      have hik := Nat.lt_of_succ_le hi
      obtain ⟨hprev, hdominates⟩ := ih hik.le
      obtain ⟨j,hj,e,he,hfstep,hSstep⟩ := step i hik
      let r := S i / f i
      have hr : 0 ≤ r := hT.trans hprev
      have hrf : r * f i = S i := div_mul_cancel₀ _ (hfpos i hik.le).ne'
      have hrj : S j ≤ r * f j :=
        (div_le_iff₀ (hfpos j (hj.trans hik.le))).mp (hdominates j hj)
      have hnext : r ≤ S (i+1) / f (i+1) := by
        apply (le_div_iff₀ (hfpos _ hi)).mpr
        have hre : T*e ≤ r*e := mul_le_mul_of_nonneg_right hprev he
        linarith only [mul_le_mul_of_nonneg_left hfstep hr, hrf, hre, hSstep,
          mul_le_mul_of_nonneg_left hrj hp]
      refine ⟨hprev.trans hnext, fun l hl => ?_⟩
      rcases Nat.eq_or_lt_of_le hl with h|h
      · rw [h]
      · exact (hdominates l (Nat.le_of_lt_succ h)).trans hnext
  exact (le_div_iff₀ (hfpos _ le_rfl)).mp (ratio k le_rfl).1

/-- Strict separation is equivalent to avoiding the closed pulses with
a shift of exactly one radius. -/
theorem survive_shift (v b : ℕ → ℝ) (d T : ℝ) (k : ℕ) :
    survive v (fun i => b i + d) (2*d) T k =
      {t | t ∈ Ioo 0 T ∧ ∀ i < k, ∀ z : ℤ, d < |t * v i + b i - (z : ℝ)|} := by
  ext t
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht, fun i hi z => lt_of_not_ge (fun hle => ?_)⟩
    obtain ⟨h₁,h₂⟩ := abs_le.mp hle
    exact h i hi ⟨z, by linarith, by linarith⟩
  · rintro ⟨ht,h⟩
    refine ⟨ht, fun i hi => ?_⟩
    rintro ⟨z,h₁,h₂⟩
    exact (h i hi z).not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

theorem adjusted_bound (hq : 1 < q) (hv : ∀ i < k, 0 < v i)
    (hr : ∀ i, i+1 < k → q * v i ≤ v (i+1))
    (f s : ℕ → ℝ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hA : 0 ≤ adjust k v p)
    (hf : f 0 = 1) (hfpos : ∀ i ≤ k, 0 < f i)
    (hfstep : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ j : ℕ, j < i ∧
      f i ≤ f (i-1) - p * f j - p*(1-p) *
        ∑ l ∈ Finset.range j, (q⁻¹) ^ (i - (l+1)))
    {T : ℝ} (hT : 0 ≤ T) :
    T * f k ≤ volume.real (survive v s p T k) + adjust k v p := by
  let S := fun i => volume.real (survive v s p T i) + adjust k v p
  have h0 : T ≤ S 0 := by
    unfold S
    rw [survive_zero, Real.volume_real_Ioo, sub_zero, max_eq_left hT]
    exact le_add_of_nonneg_right hA
  refine compare_window S f hp hT h0 hf hfpos ?_
  intro i hi
  obtain ⟨j,hji,hj⟩ := hfstep (i+1) (Nat.succ_pos i) hi
  have hji' := Nat.le_of_lt_succ hji
  let e := p*(1-p) * ∑ l ∈ Finset.range j, (q⁻¹) ^ (i-l)
  have he : 0 ≤ e := by
    have hq0 : 0 < q := by linarith
    exact mul_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) (by positivity)
  refine ⟨j, hji', e, he, ?_, ?_⟩
  · simpa only [Nat.succ_sub_succ_eq_sub, Nat.sub_zero] using hj
  · have hw := survive_step s hp hp' hT hji' (fun l hl => hv l (hl.trans_lt hi))
    have hc := cost_bound hq hv hr hp hp' hT hi hji'
    unfold S e
    linarith only [hw, hc]

end Removal

open Removal

/-- Positive lower density in the form of a uniform, eventually linear
lower bound on the length of the set of strictly separated times. -/
theorem positive_density {k : ℕ} {q : ℝ} (hk : 2 ≤ k) (hq : 1 < q)
    (a : Admissible k q) (v b : ℕ → ℝ) (hv : ∀ i < k, 0 < v i)
    (hr : ∀ i, i+1 < k → q * v i ≤ v (i+1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
      c * T ≤ volume.real {t | t ∈ Ioo (0:ℝ) T ∧ ∀ i < k, ∀ z : ℤ,
        1 / ((k:ℝ)+1) < |t * v i + b i - (z:ℝ)|} := by
  obtain ⟨f,hf,hfpos,hfstep⟩ := a
  let p := 2 / ((k:ℝ)+1)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := by
    have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
    exact (div_le_iff₀ (by positivity : 0 < (k:ℝ)+1)).mpr (by linarith)
  have hA : 0 ≤ adjust k v p := by
    unfold adjust
    exact mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hp') (hv 0 (by omega)).le)
  have hc : 0 < f k / 2 := half_pos (hfpos k le_rfl)
  refine ⟨f k / 2, hc, adjust k v p / (f k / 2), fun T hT => ?_⟩
  have hT' := (div_nonneg hA hc.le).trans hT
  have hB := adjusted_bound hq hv hr f (fun i => b i + 1 / ((k:ℝ)+1))
    hp hp' hA hf hfpos hfstep hT'
  rw [← survive_shift, show 2 * (1 / ((k:ℝ)+1)) = p by unfold p; ring]
  linarith only [hB, (div_le_iff₀ hc).mp hT]

end Ratio
