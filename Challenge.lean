module
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section
open MeasureTheory Set

namespace LonelyRunnerRatio

theorem strict_density (k : ℕ) (hk : 2 ≤ k) (v b : Fin k → ℝ)
    (hv : ∀ i, 0 < v i)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      ((k:ℝ)+1) ^ (6/((k:ℝ)+1)) ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
      c * T ≤ volume.real {t | t ∈ Ioo (0:ℝ) T ∧ ∀ i : Fin k,
        1 / ((k:ℝ)+1) < dist (↑(t * v i + b i) : UnitAddCircle) 0} := by sorry

theorem shifted (k : ℕ) (hk : 1 ≤ k) (v b : Fin k → ℝ)
    (hv : ∀ i, 0 < v i)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      ((k:ℝ)+1) ^ (6/((k:ℝ)+1)) ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k,
      1 / ((k:ℝ)+1) ≤ dist (↑(t * v i + b i) : UnitAddCircle) 0 := by sorry

theorem density_from_1000 (k : ℕ) (hk : 1000 ≤ k) (v b : Fin k → ℝ)
    (hv : ∀ i, 0 < v i)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      1 + (19*Real.log k / 4 + 7) / k ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
      c * T ≤ volume.real {t | t ∈ Ioo (0:ℝ) T ∧ ∀ i : Fin k,
        1 / ((k:ℝ)+1) < dist (↑(t * v i + b i) : UnitAddCircle) 0} := by sorry

theorem density_from_10000 (k : ℕ) (hk : 10000 ≤ k) (v b : Fin k → ℝ)
    (hv : ∀ i, 0 < v i)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      1 + (19*Real.log k / 4 + 6) / k ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
      c * T ≤ volume.real {t | t ∈ Ioo (0:ℝ) T ∧ ∀ i : Fin k,
        1 / ((k:ℝ)+1) < dist (↑(t * v i + b i) : UnitAddCircle) 0} := by sorry

theorem designated (k : ℕ) (hk : 1 ≤ k)
    (speed : Fin (k+1) ↪ ℝ) (lonely : Fin (k+1) → ℝ → Prop)
    (lonely_def : ∀ r t, lonely r t ↔
      ∀ r2 : Fin (k+1), r2 ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / (↑(k+1:ℕ) : ℝ))
    (r : Fin (k+1)) (v : Fin k → ℝ) (hv : ∀ i, 0 < v i)
    (covers : ∀ r2 : Fin (k+1), r2 ≠ r → ∃ i, v i = |speed r - speed r2|)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      ((k:ℝ)+1) ^ (6/((k:ℝ)+1)) ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ t ≥ 0, lonely r t := by sorry

end LonelyRunnerRatio
