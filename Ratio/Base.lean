module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace Ratio

def Admissible (k : ℕ) (q : ℝ) : Prop :=
  ∃ f : ℕ → ℝ, f 0 = 1 ∧ (∀ i ≤ k, 0 < f i) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ j : ℕ, j < i ∧
      f i ≤ f (i - 1) - (2 / ((k : ℝ) + 1)) * f j -
        (2 / ((k : ℝ) + 1)) * (1 - 2 / ((k : ℝ) + 1)) *
        ∑ l ∈ Finset.range j, (q⁻¹) ^ (i - (l+1))
end Ratio
