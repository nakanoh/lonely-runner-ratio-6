module
public import Ratio.Uniform

public section
open MeasureTheory Set

namespace LonelyRunnerRatio

theorem strict_density (k : ℕ) (hk : 2 ≤ k) (v b : Fin k → ℝ)
    (hv : ∀ i, 0 < v i)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      ((k:ℝ)+1) ^ (6/((k:ℝ)+1)) ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
      c * T ≤ volume.real {t | t ∈ Ioo (0:ℝ) T ∧ ∀ i : Fin k,
        1 / ((k:ℝ)+1) < dist (↑(t * v i + b i) : UnitAddCircle) 0} := by
  obtain ⟨q,hq,hQ,a⟩ := Ratio.uniform_test k hk
  exact Ratio.density_from_test hk hq hQ a v b hv hr

theorem shifted (k : ℕ) (hk : 1 ≤ k) (v b : Fin k → ℝ)
    (hv : ∀ i, 0 < v i)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      ((k:ℝ)+1) ^ (6/((k:ℝ)+1)) ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ t : ℝ, 0 < t ∧ ∀ i : Fin k,
      1 / ((k:ℝ)+1) ≤ dist (↑(t * v i + b i) : UnitAddCircle) 0 := by
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst k
    obtain ⟨t,ht,hs⟩ := Ratio.single (v 0) (b 0) (hv 0)
    refine ⟨t,ht,fun i => ?_⟩
    rw [Subsingleton.elim i 0, Nat.cast_one, one_add_one_eq_two]
    exact hs
  · obtain ⟨c,hc,T₀,hT⟩ := strict_density k h v b hv hr
    have hpos := mul_pos hc (show (0:ℝ) < max T₀ 1 from zero_lt_one.trans_le (le_max_right _ _))
    obtain ⟨t,ht,hs⟩ := nonempty_of_measureReal_ne_zero
      (hpos.trans_le (hT (max T₀ 1) (le_max_left _ _))).ne'
    exact ⟨t, ht.1, fun i => (hs i).le⟩

theorem density_from_1000 (k : ℕ) (hk : 1000 ≤ k) (v b : Fin k → ℝ)
    (hv : ∀ i, 0 < v i)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      1 + (19*Real.log k / 4 + 7) / k ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
      c * T ≤ volume.real {t | t ∈ Ioo (0:ℝ) T ∧ ∀ i : Fin k,
        1 / ((k:ℝ)+1) < dist (↑(t * v i + b i) : UnitAddCircle) 0} := by
  have hk' : 2 ≤ k := by omega
  exact Ratio.density_from_test hk' (Ratio.log_ratio_gt_one k hk' 7 (by norm_num))
    le_rfl (Ratio.analytic7 k hk) v b hv hr

theorem density_from_10000 (k : ℕ) (hk : 10000 ≤ k) (v b : Fin k → ℝ)
    (hv : ∀ i, 0 < v i)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      1 + (19*Real.log k / 4 + 6) / k ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, ∀ T ≥ T₀,
      c * T ≤ volume.real {t | t ∈ Ioo (0:ℝ) T ∧ ∀ i : Fin k,
        1 / ((k:ℝ)+1) < dist (↑(t * v i + b i) : UnitAddCircle) 0} := by
  have hk' : 2 ≤ k := by omega
  exact Ratio.density_from_test hk' (Ratio.log_ratio_gt_one k hk' 6 (by norm_num))
    le_rfl (Ratio.analytic6 k hk) v b hv hr

theorem designated (k : ℕ) (hk : 1 ≤ k)
    (speed : Fin (k+1) ↪ ℝ) (lonely : Fin (k+1) → ℝ → Prop)
    (lonely_def : ∀ r t, lonely r t ↔
      ∀ r2 : Fin (k+1), r2 ≠ r →
        dist (t * speed r : UnitAddCircle) (t * speed r2) ≥ 1 / (↑(k+1:ℕ) : ℝ))
    (r : Fin (k+1)) (v : Fin k → ℝ) (hv : ∀ i, 0 < v i)
    (covers : ∀ r2 : Fin (k+1), r2 ≠ r → ∃ i, v i = |speed r - speed r2|)
    (hr : ∀ (i : ℕ) (h : i+1 < k),
      ((k:ℝ)+1) ^ (6/((k:ℝ)+1)) ≤ v ⟨i+1,h⟩ / v ⟨i,Nat.lt_of_succ_lt h⟩) :
    ∃ t ≥ 0, lonely r t := by
  obtain ⟨t,ht,hs⟩ := shifted k hk v (fun _ => 0) hv hr
  refine ⟨t,ht.le,(lonely_def r t).mpr fun r2 h2 => ?_⟩
  obtain ⟨i,hi⟩ := covers r2 h2
  rw [← Ratio.relative, ← hi, Nat.cast_add, Nat.cast_one]
  simpa only [add_zero] using hs i

end LonelyRunnerRatio
