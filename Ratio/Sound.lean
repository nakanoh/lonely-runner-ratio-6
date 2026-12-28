module
public import Ratio.Schedule
public import Ratio.Packed
public import Ratio.Finite
import Mathlib.Tactic.Positivity

public section
namespace Ratio
open Finset

/-- Correctness of the tail of a certificate, starting from any valid state. -/
theorem run_sound (k u : ℕ) (q : ℝ) (hk : 2 ≤ k) (hq : 0 < q)
    (hu : q⁻¹ ≤ (u : ℝ) / B) (m i bits lag pow err pack : ℕ)
    (hlen : i + m = k) (hl : lag ≤ i)
    (hp : (A : ℝ) * (q⁻¹)^lag ≤ pow)
    (he : (A : ℝ) * (∑ l ∈ range (i-lag), (q⁻¹)^(i-(l+1))) ≤ err)
    (hg : Good k q i (history pack i))
    (hc : run (k+1) u m bits lag pow err pack = true) :
    Admissible k q := by
  induction m generalizing i bits lag pow err pack with
  | zero =>
    rw [Nat.add_zero] at hlen
    subst i
    exact ⟨history pack k, hg⟩
  | succ m ih =>
    rw [run] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hd, hf⟩, hr⟩ := hc
    obtain ⟨hl', hp', he'⟩ := delay_step B (by decide) i lag pow err u bits q⁻¹ A
      (inv_nonneg.mpr hq.le) hu hl hp he
    have hg' := packed_step k i pack _ _ q hk hd hl' he' hg hf
    exact ih (i+1) _ _ _ _ _ (by omega) hl' hp' he' hg' hr

theorem sound (k u bits : ℕ) (hk : 2 ≤ k) (hc : check k u bits = true) :
    Admissible k (((k:ℝ)+1) ^ (6/((k:ℝ)+1))) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨_, hc⟩, hr⟩ := hc
  have hu := reciprocal_bound (k+1) u (by omega) hc
  rw [Nat.cast_add, Nat.cast_one] at hu
  apply run_sound k u _ hk (by positivity) hu k 0 bits 0 A 0 A (by omega) le_rfl
    (by simp) (by simp) _ hr
  have h0 : history A 0 0 = 1 := by
    have ha : (A : ℝ) ≠ 0 := by unfold A; positivity
    simp only [history, Nat.sub_zero, pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show A < S by decide), div_self ha]
  refine ⟨h0, ?_, ?_⟩
  · intro r hr'
    rw [Nat.eq_zero_of_le_zero hr', h0]
    exact zero_lt_one
  · intro r h1 h2
    omega

theorem finite_admissible (k : ℕ) (hk : 2 ≤ k) (hmax : k ≤ 999) :
    Admissible k (((k:ℝ)+1) ^ (6/((k:ℝ)+1))) := by
  obtain ⟨u, bits, h⟩ := finite_certificate k hk hmax
  exact sound k u bits hk h
end Ratio
