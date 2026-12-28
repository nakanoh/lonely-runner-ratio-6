module

public import Ratio.AnalyticLog
public import Ratio.Base

/-! The delay polynomial as an admissible certificate in the infinite range. -/

@[expose] public section
noncomputable section
namespace Ratio
namespace Analytic

theorem partial_sum_bound {i j : ℕ} {q : ℝ} (hq : 1 < q) (hj : j ≤ i) :
    (q-1) * (∑ l ∈ Finset.range j, (q⁻¹) ^ (i-(l+1))) ≤ q * (q⁻¹) ^ (i-j) := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  induction j with
  | zero =>
    rw [Finset.sum_range_zero, mul_zero]
    positivity
  | succ j ih =>
    have hx := ih (by omega)
    rw [show i-j = (i-(j+1))+1 by omega, pow_succ', ← mul_assoc,
      mul_inv_cancel₀ hq₀.ne', one_mul] at hx
    rw [Finset.sum_range_succ, mul_add]
    linarith

theorem tail_sum_bound {q : ℝ} (hq : 1 < q) (i h : ℕ) :
    (∑ l ∈ Finset.range (i-h), (q⁻¹) ^ (i-(l+1))) ≤ tail q h := by
  by_cases hh : h ≤ i
  · have hs := partial_sum_bound hq (Nat.sub_le i h)
    rw [Nat.sub_sub_self hh] at hs
    apply (le_div_iff₀ (sub_pos.mpr hq)).mpr
    rwa [mul_comm]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hh), Finset.sum_range_zero]
    exact (tail_pos hq h).le

/-- The affine normalization subtracts the full geometric tail and restores
the initial value to one. A step of size 2/k covers both terms in the
admissibility condition. -/
theorem normalize_step {k E X Y Z S : ℝ}
    (hk : 1 ≤ k) (hE₀ : 0 < E) (hE : E < 1) (hZ : E < Z)
    (hS : S ≤ E) (hstep : (2/k) * Z ≤ X-Y) :
    (Y-E)/(1-E) ≤ (X-E)/(1-E) - (2/(k+1)) * ((Z-E)/(1-E)) -
      (2/(k+1)) * (1 - 2/(k+1)) * S := by
  have hk' : 0 < k := zero_lt_one.trans_le hk
  have hD := sub_pos.mpr hE
  let p := 2/(k+1)
  have hp : 0 < p := by unfold p; positivity
  have hpk : p ≤ 2/k := by unfold p; gcongr; linarith
  have hp₁ : p ≤ 1 := (div_le_one (by positivity : 0 < k+1)).mpr (by linarith)
  have h₁ : p*Z ≤ X-Y :=
    (mul_le_mul_of_nonneg_right hpk (hE₀.trans hZ).le).trans hstep
  have h₂ : p*(1-p)*S*(1-E) ≤ p*E := by
    have hc : 0 ≤ 1-p := sub_nonneg.mpr hp₁
    calc
      _ ≤ p*(1-p)*E*(1-E) := by gcongr
      _ ≤ p*1*E*1 := by gcongr <;> linarith
      _ = _ := by ring
  apply (mul_le_mul_iff_left₀ hD).mp
  rw [sub_mul, sub_mul, mul_assoc (2/(k+1)) ((Z-E)/(1-E)) (1-E),
    div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne', div_mul_cancel₀ _ hD.ne']
  unfold p at h₁ h₂
  linarith only [h₁,h₂]

theorem delay_time {k i h : ℕ} {a : ℝ} (hk : 0 < (k:ℝ)) (hh : (h:ℝ) ≤ a*k) :
    (i:ℝ)/k-a ≤ ((i-h:ℕ):ℝ)/k := by
  rw [le_div_iff₀ hk, sub_mul, div_mul_cancel₀ _ hk.ne']
  rcases le_total h i with h'|h'
  · rw [Nat.cast_sub h']
    linarith
  · have hl : (i:ℝ) ≤ h := by exact_mod_cast h'
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero]
    linarith

theorem admissible_of_parameters {k : ℕ} {q : ℝ} (hk : 1 ≤ k) (hp : Parameters k q) :
    Admissible k q := by
  obtain ⟨hq,a,h,ha,hb,h₁,hh,hfinal⟩ := hp
  let E := tail q h
  have hE₀ : 0 < E := tail_pos hq h
  have hk₁ : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := zero_lt_one.trans_le hk₁
  have hz : F a 0 = 1 := (history (a := a) (by linarith) le_rfl).2.2.2.2
  have hE : E < 1 := hfinal.trans_le ((antitone ha hb 0 1 zero_le_one le_rfl).trans hz.le)
  have hF : ∀ i : ℕ, i ≤ k → E < F a (i/k) := by
    intro i hi
    have hit : (i:ℝ)/k ≤ 1 := (div_le_one hk₀).mpr (by exact_mod_cast hi)
    exact hfinal.trans_le (antitone ha hb _ 1 hit le_rfl)
  refine ⟨fun i => (F a (i/k)-E)/(1-E), ?_, ?_, ?_⟩
  · simp only [Nat.cast_zero, zero_div, hz, div_self (sub_pos.mpr hE).ne']
  · intro i hi
    exact div_pos (sub_pos.mpr (hF i hi)) (sub_pos.mpr hE)
  intro i hi hi'
  have hj := Nat.sub_lt (show 0 < i from hi) (show 0 < h from h₁)
  refine ⟨i-h, hj, normalize_step hk₁ hE₀ hE (hF _ (hj.le.trans hi'))
    (tail_sum_bound hq i h) ?_⟩
  have hx : 0 ≤ ((i-1:ℕ):ℝ)/k := by positivity
  have hxy : ((i-1:ℕ):ℝ)/k < (i:ℝ)/k := by
    rw [Nat.cast_sub hi, Nat.cast_one]
    exact (div_lt_div_iff_of_pos_right hk₀).mpr (by linarith)
  have hz' : ((i-h:ℕ):ℝ)/k ≤ 1 :=
    (div_le_one hk₀).mpr (Nat.cast_le.mpr (hj.le.trans hi'))
  have hstep := decrement ha hb hx hxy (delay_time hk₀ hh) hz'
  rwa [show 2*((i:ℝ)/k-((i-1:ℕ):ℝ)/k) = 2/k by
    rw [Nat.cast_sub hi, Nat.cast_one]
    ring] at hstep

end Analytic

open Analytic

theorem analytic7 (k : ℕ) (hk : 1000 ≤ k) :
    Admissible k (1 + (19*Real.log k / 4 + 7) / k) :=
  admissible_of_parameters (by omega) (params7 (by exact_mod_cast hk))

theorem analytic6 (k : ℕ) (hk : 10000 ≤ k) :
    Admissible k (1 + (19*Real.log k / 4 + 6) / k) :=
  admissible_of_parameters (by omega) (params6 (by exact_mod_cast hk))

theorem power_ge7 (k : ℕ) (hk : 1000 ≤ k) :
    1 + (19*Real.log k / 4 + 7) / k ≤ ((k:ℝ)+1) ^ (6/((k:ℝ)+1)) := by
  have hk' : 1000 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  have hL := lower_log_thousand.trans (Real.log_le_log (by norm_num) hk')
  have hL₀ : 0 ≤ Real.log k := by linarith
  have hL₁ := Real.log_le_log hk₀ (show (k:ℝ) ≤ k+1 by linarith)
  rw [Real.rpow_def_of_pos (by positivity)]
  calc
    _ ≤ 1 + 577/100 * Real.log k / k := by gcongr; linarith
    _ = 1 + Real.log k * ((577/100) / k) := by ring
    _ ≤ 1 + Real.log (k+1) * (6/((k:ℝ)+1)) := by
      have hc : (577/100)/(k:ℝ) ≤ 6/((k:ℝ)+1) := by
        rw [div_le_div_iff₀ hk₀ (by positivity)]
        linarith
      gcongr
      exact hL₀.trans hL₁
    _ ≤ _ := by rw [add_comm 1]; exact Real.add_one_le_exp _

end Ratio
