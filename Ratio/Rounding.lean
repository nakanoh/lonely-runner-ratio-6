module
public import Ratio.Base
public import Ratio.IntCheck
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace Ratio
theorem up_bound (x y : ℕ) (hy : 0 < y) : (x : ℝ) ≤ (up x y : ℝ) * y := by
  suffices x ≤ up x y * y by exact_mod_cast this
  have h := Nat.div_add_mod (x + y - 1) y
  have h' := Nat.mod_lt (x + y - 1) hy
  rw [Nat.mul_comm] at h
  unfold up
  omega
end Ratio
