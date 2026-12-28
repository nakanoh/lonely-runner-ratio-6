module
public import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith

public section
namespace Ratio

/-- Avoiding every integer by a strict margin yields the same margin on the circle. -/
theorem circle_strict (x d : ℝ) (h : ∀ z : ℤ, d < |x - (z:ℝ)|) :
    d < dist (x : UnitAddCircle) 0 := by
  rw [dist_zero_right, UnitAddCircle.norm_eq]
  exact h (round x)

/-- With a single positive relative speed, a positive time at an antipode
can be obtained for every initial phase. -/
theorem single (v b : ℝ) (hv : 0 < v) :
    ∃ t : ℝ, 0 < t ∧ 1 / (2:ℝ) ≤ dist (↑(t*v+b) : UnitAddCircle) 0 := by
  obtain ⟨m, hm⟩ := exists_int_gt b
  have hm' : (↑(m:ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff 1).mpr ⟨m, by simp⟩
  refine ⟨((m:ℝ) + 1/2 - b) / v, div_pos (by linarith) hv, ?_⟩
  rw [div_mul_cancel₀ _ hv.ne', sub_add_cancel, AddCircle.coe_add, hm', zero_add,
      dist_zero_right, AddCircle.norm_half_period_eq, abs_one]

/-- The magnitude of the relative speed gives the distance from the designated
runner when all runners start at the origin. -/
theorem relative (t a b : ℝ) :
    dist (↑(t * |a-b|) : UnitAddCircle) 0 =
      dist (↑(t*a) : UnitAddCircle) (↑(t*b) : UnitAddCircle) := by
  rw [dist_zero_right, dist_eq_norm, ← AddCircle.coe_sub, ← mul_sub]
  rcases le_total 0 (a-b) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, AddCircle.coe_neg, norm_neg]

end Ratio
