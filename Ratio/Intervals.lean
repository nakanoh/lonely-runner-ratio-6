module
public import Ratio.IntCheck

@[expose] public section
namespace Ratio

/-- Existence of an integer witness for a fixed number of relative speeds. -/
def HasRow (k : Nat) : Prop := ∃ u bits : Nat, check k u bits = true

/-- Every row, including both endpoints, has been verified. -/
def Rows (a b : Nat) : Prop := ∀ k : Nat, a ≤ k → k ≤ b → HasRow k

theorem singleRow {a : Nat} (h : HasRow a) : Rows a a := by
  intro k ha hb
  exact (Nat.le_antisymm ha hb) ▸ h

theorem joinRows {a b c : Nat} (h : Rows a b) (j : Rows (b+1) c) : Rows a c := by
  intro k ha hc
  exact if hb : k ≤ b then h k ha hb else j k (Nat.lt_of_not_ge hb) hc

end Ratio
