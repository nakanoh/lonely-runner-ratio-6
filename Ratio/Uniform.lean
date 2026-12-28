module
public import Ratio.Analytic
public import Ratio.Sound
public import Ratio.Measure
public import Ratio.Bridge

public section
namespace Ratio
open MeasureTheory Set

theorem log_ratio_gt_one (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c) :
    1 < 1 + (19*Real.log k / 4 + c) / k := by
  have hk' : 1 < (k:ℝ) := by exact_mod_cast hk
  have hL : 0 < Real.log k := Real.log_pos hk'
  have hk0 : 0 < (k:ℝ) := zero_lt_one.trans hk'
  exact lt_add_of_pos_right _ (by positivity)

theorem uniform_test (k : ℕ) (hk : 2 ≤ k) :
    ∃ q : ℝ, 1 < q ∧ q ≤ ((k:ℝ)+1) ^ (6/((k:ℝ)+1)) ∧ Admissible k q := by
  by_cases hf : k ≤ 999
  · have hk' : (0:ℝ) < k := Nat.cast_pos.mpr (by omega)
    exact ⟨_, Real.one_lt_rpow (by linarith) (by positivity), le_rfl, finite_admissible k hk hf⟩
  · have ha : 1000 ≤ k := by omega
    exact ⟨_, log_ratio_gt_one k hk 7 (by norm_num), power_ge7 k ha, analytic7 k ha⟩

theorem density_from_test {k : ℕ} {q Q : ℝ} (hk : 2 ≤ k)
    (hq : 1 < q) (hQ : q ≤ Q) (a : Admissible k q)
    (v b : Fin k → ℝ) (hv : ∀ i, 0 < v i)
    (hr : ∀ (i : ℕ) (h : i+1 < k), Q ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
      c * T ≤ volume.real {t | t ∈ Ioo (0:ℝ) T ∧ ∀ i : Fin k,
        1 / ((k:ℝ)+1) < dist (↑(t * v i + b i) : UnitAddCircle) 0} := by
  let V := fun i => if h : i < k then v ⟨i,h⟩ else 0
  let B' := fun i => if h : i < k then b ⟨i,h⟩ else 0
  have hv' : ∀ i < k, 0 < V i := by
    intro i hi
    simpa only [V, dite_eq_left hi] using hv ⟨i,hi⟩
  have hr' : ∀ i, i+1 < k → q * V i ≤ V (i+1) := by
    intro i hi
    simp only [V, dite_eq_left hi, dite_eq_left (Nat.lt_of_succ_lt hi)]
    exact (le_div_iff₀ (hv _)).mp (hQ.trans (hr i hi))
  obtain ⟨c,hc,T₀,hT⟩ := positive_density hk hq a V B' hv' hr'
  refine ⟨c,hc,T₀, fun T ht => (hT T ht).trans (measureReal_mono ?_ ?_)⟩
  · intro t ht'
    refine ⟨ht'.1, fun i => circle_strict _ _ ?_⟩
    simpa only [V, B', dite_eq_left i.isLt] using ht'.2 i.val i.isLt
  · exact measure_ne_top_of_subset (fun _ h => h.1) (measure_Ioo_lt_top (a := 0) (b := T)).ne

end Ratio
