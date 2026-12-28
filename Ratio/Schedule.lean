module
public import Ratio.Rounding
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section
namespace Ratio
open Finset

theorem reciprocal_bound (n u : ℕ) (hn : 0 < n)
    (h : B^n ≤ n^6 * u^n) : ((n : ℝ) ^ (6 / (n : ℝ)))⁻¹ ≤ (u : ℝ) / B := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hb : 0 < (B : ℝ) := by unfold B; positivity
  rw [inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, le_div_iff₀ hb, one_mul]
  apply le_of_pow_le_pow_left₀ hn.ne' (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast hn'.le, div_mul_cancel₀ _ hn'.ne', mul_comm]
  have heq : (n : ℝ) ^ (6 : ℝ) = (n : ℝ)^6 := by
    simp
  rw [heq]
  exact_mod_cast h

private theorem round_mul (b : ℕ) (hb : 0 < b) (r : ℝ) (u : ℕ) (hr : 0 ≤ r) (hu : r ≤ (u : ℝ) / b)
    (x : ℝ) (p : ℕ) (hp : x ≤ p) : x * r ≤ (up (p * u) b : ℝ) := by

  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  refine (mul_le_mul hp hu hr (Nat.cast_nonneg p)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ hb', ← Nat.cast_mul]
  exact up_bound _ _ hb

private theorem sum_delay (i lag : ℕ) (_hl : lag ≤ i) (r : ℝ) :
    (∑ l ∈ range (i - lag), r ^ (i + 1 - (l + 1))) =
    (∑ l ∈ range (i - lag), r ^ (i - (l + 1))) * r := by
  rw [sum_mul]
  refine sum_congr rfl fun l h => ?_
  have := mem_range.mp h
  rw [show i + 1 - (l + 1) = i - (l + 1) + 1 by omega, pow_succ]

theorem delay_step (b : ℕ) (hb : 0 < b) (i lag pow err u bits : ℕ) (r a : ℝ)
    (hr : 0 ≤ r) (hu : r ≤ (u : ℝ) / b)
    (hl : lag ≤ i) (hp : a * r ^ lag ≤ pow)
    (he : a * (∑ l ∈ range (i-lag), r ^ (i-(l+1))) ≤ err) :
    let d := lag + 1 - bits % 2
    let p := if bits % 2 = 0 then up (pow * u) b else pow
    let e := up (err * u) b + (if bits % 2 = 0 then 0 else p)
    d ≤ i + 1 ∧ a * r ^ d ≤ p ∧
    a * (∑ l ∈ range (i+1-d), r ^ (i+1-(l+1))) ≤ e := by
  have heb := round_mul b hb r u hr hu _ err he
  dsimp only
  rcases Nat.mod_two_eq_zero_or_one bits with h | h
  · simp only [h, Nat.sub_zero, ite_true, Nat.add_zero]
    refine ⟨by omega, ?_, ?_⟩
    · rw [pow_succ, ← mul_assoc]
      exact round_mul b hb r u hr hu _ pow hp
    · rw [Nat.add_sub_add_right i 1 lag, sum_delay i lag hl, ← mul_assoc]
      exact heb
  · simp only [h, Nat.add_sub_cancel, Nat.one_ne_zero, ite_false, Nat.cast_add]
    refine ⟨by omega, hp, ?_⟩
    rw [show i+1-lag = i-lag+1 by omega, sum_range_succ,
      show i+1-(i-lag+1) = lag by omega, sum_delay i lag hl, mul_add, ← mul_assoc]
    exact add_le_add heb hp
end Ratio
