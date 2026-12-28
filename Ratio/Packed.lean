module
public import Ratio.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
namespace Ratio

/-- Decode the comparison at step r after the first i steps. -/
noncomputable def history (pack i r : ℕ) : ℝ := (↑(pack / S^(i-r) % S) : ℝ) / A

/-- Invariant on the first i comparisons, for a fixed total k. -/
def Good (k : ℕ) (q : ℝ) (i : ℕ) (f : ℕ → ℝ) : Prop :=
  f 0 = 1 ∧ (∀ r ≤ i, 0 < f r) ∧
    ∀ r : ℕ, 1 ≤ r → r ≤ i → ∃ j : ℕ, j < r ∧
      f r ≤ f (r-1) - (2 / ((k:ℝ)+1)) * f j -
        (2 / ((k:ℝ)+1)) * (1 - 2 / ((k:ℝ)+1)) *
        ∑ l ∈ Finset.range j, (q⁻¹) ^ (r - (l+1))

theorem history_old (pack i f : ℕ) (hf : f < S) (r : ℕ) (hr : r ≤ i) :
    history (pack*S+f) (i+1) r = history pack i r := by
  have hS : 0 < S := by decide
  unfold history
  rw [Nat.succ_sub hr, pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_comm (pack*S),
      Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt hf, Nat.zero_add]

theorem history_new (pack i f : ℕ) (hf : f < S) :
    history (pack*S+f) (i+1) (i+1) = (f : ℝ) / A := by
  unfold history
  rw [Nat.sub_self, pow_zero, Nat.div_one, Nat.add_comm (pack*S),
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hf]

/-- Rounding upward bounds the loss. Subtraction is exact because
the checked remainder is strictly positive. -/
theorem history_loss (n a j e : ℕ) (v : ℝ) (hn : 2 ≤ n) (he : (A:ℝ) * v ≤ e) :
    let loss := up (2 * (n * j + (n-2)*e)) (n*n)
    0 < a - loss →
      (↑(a - loss) : ℝ) / A ≤ (a:ℝ) / A - (2 / (n:ℝ)) * ((j:ℝ) / A) -
        (2 / (n:ℝ)) * (1 - 2 / (n:ℝ)) * v := by
  intro loss hl
  have hA : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A by decide)
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 0 < (n:ℝ) := by linarith
  have hpn : 0 < n := by omega
  have h1 : (↑(2 * (n * j + (n-2)*e)) : ℝ) ≤ (loss:ℝ) * ↑(n*n) :=
    up_bound _ _ (Nat.mul_pos hpn hpn)
  have h2 := mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hn')
  push_cast [Nat.cast_sub hn] at h1
  rw [Nat.cast_sub (Nat.lt_of_sub_pos hl).le]
  field_simp
  linarith only [h1, h2]

theorem packed_step (k i pack d e : ℕ) (q : ℝ) (hk : 2 ≤ k) (hd : 0 < d)
    (hle : d ≤ i+1)
    (herr : (A:ℝ) * (∑ l ∈ Finset.range (i+1-d), (q⁻¹) ^ (i+1-(l+1))) ≤ e)
    (hg : Good k q i (history pack i)) :
    let n := k+1
    let f := pack % S - up (2 * (n * (pack / S^(d-1) % S) + (n-2)*e)) (n*n)
    0 < f → Good k q (i+1) (history (pack*S+f) (i+1)) := by
  intro n f hf
  have hfS : f < S := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ (by decide : 0 < S))
  have hold := history_old pack i f hfS
  obtain ⟨h0, hp, hc⟩ := hg
  refine ⟨(hold 0 (Nat.zero_le i)).trans h0, ?_, ?_⟩
  · intro r hr
    rcases Nat.eq_or_lt_of_le hr with heq | hlt
    · rw [heq, history_new pack i f hfS]
      exact div_pos (Nat.cast_pos.mpr hf) (Nat.cast_pos.mpr (by decide : 0 < A))
    · rw [hold r (Nat.le_of_lt_succ hlt)]
      exact hp r (Nat.le_of_lt_succ hlt)
  · intro r hr hr'
    rcases Nat.eq_or_lt_of_le hr' with heq | hlt
    · subst r
      refine ⟨i+1-d, by omega, ?_⟩
      rw [history_new pack i f hfS, Nat.add_sub_cancel, hold i (Nat.le_refl i),
          hold (i+1-d) (by omega)]
      have h := history_loss n (pack % S) (pack / S^(d-1) % S) e _
        (show 2 ≤ k+1 by omega) herr hf
      dsimp [n] at h
      rw [Nat.cast_add, Nat.cast_one] at h
      unfold history
      rw [Nat.sub_self, pow_zero, Nat.div_one, show i - (i+1-d) = d-1 by omega]
      exact h
    · have hri := Nat.le_of_lt_succ hlt
      obtain ⟨j, hj, hb⟩ := hc r hr hri
      refine ⟨j, hj, ?_⟩
      rw [hold r hri, hold (r-1) (by omega), hold j (by omega)]
      exact hb

end Ratio
