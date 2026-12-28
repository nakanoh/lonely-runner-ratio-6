module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Truncated powers and the five stages of the delay comparison. -/

@[expose] public section
noncomputable section
namespace Ratio.Analytic
open Set Filter

/-- Both one-sided derivatives agree at the knot. -/
theorem truncated_deriv (x b : ℝ) (n : ℕ) (hn : n ≠ 0) :
    HasDerivAt (fun t => max 0 (t-b) ^ (n+1))
      (((n+1 : ℕ) : ℝ) * max 0 (x-b) ^ n) x := by
  have hd : HasDerivAt (fun t => (t-b) ^ (n+1)) (((n+1 : ℕ) : ℝ) * (x-b)^n) x := by
    simpa only [Nat.add_sub_cancel, mul_one] using
      ((hasDerivAt_id' x).sub_const b).fun_pow (n+1)
  have h₀ : ∀ t ∈ Iic b, max 0 (t-b) ^ (n+1) = (0 : ℝ) := by
    intro t ht
    simp [max_eq_left (sub_nonpos.mpr ht)]
  have h₁ : ∀ t ∈ Ici b, max 0 (t-b) ^ (n+1) = (t-b) ^ (n+1) := by
    intro t ht
    rw [max_eq_right (sub_nonneg.mpr ht)]
  rcases lt_trichotomy x b with h|h|h
  · rw [max_eq_left (sub_nonpos.mpr h.le), zero_pow hn, mul_zero]
    exact (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
      (eventually_of_mem (Iic_mem_nhds h) h₀)
  · subst x
    simp only [sub_self, max_self, zero_pow hn, mul_zero] at hd ⊢
    rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := b)]
    exact ((hasDerivAt_const b (0:ℝ)).hasDerivWithinAt.congr_of_mem h₀ self_mem_Iic).union
      (hd.hasDerivWithinAt.congr_of_mem h₁ self_mem_Ici)
  · rw [max_eq_right (sub_nonneg.mpr h.le)]
    exact hd.congr_of_eventuallyEq (eventually_of_mem (Ici_mem_nhds h) h₁)

def F₁ (t : ℝ) : ℝ := 1 - 2 * max 0 t
def F₂ (a t : ℝ) : ℝ := F₁ t + 2 * max 0 (t-a)^2
def F₃ (a t : ℝ) : ℝ := F₂ a t + (-4/3) * max 0 (t-2*a)^3
def F₄ (a t : ℝ) : ℝ := F₃ a t + (2/3) * max 0 (t-3*a)^4
def F (a t : ℝ) : ℝ := F₄ a t + (-4/15) * max 0 (t-4*a)^5

theorem deriv₁ (x : ℝ) (hx : 0 < x) : HasDerivAt F₁ (-2) x := by
  have h : HasDerivAt (fun t => 1 - 2*t) (-2 : ℝ) x := by
    simpa using ((hasDerivAt_id' x).const_mul 2).const_sub 1
  apply h.congr_of_eventuallyEq
  exact eventually_of_mem (Ici_mem_nhds hx) (fun t ht => by rw [F₁, max_eq_right ht])

theorem deriv₂ (a x : ℝ) (hx : 0 < x) : HasDerivAt (F₂ a) (-2 * F₁ (x-a)) x := by
  apply ((deriv₁ x hx).fun_add
    ((truncated_deriv x a 1 (by decide)).const_mul 2)).congr_deriv
  unfold F₁
  push_cast
  ring

theorem deriv₃ (a x : ℝ) (hx : 0 < x) : HasDerivAt (F₃ a) (-2 * F₂ a (x-a)) x := by
  apply ((deriv₂ a x hx).fun_add
    ((truncated_deriv x (2*a) 2 (by decide)).const_mul (-4/3))).congr_deriv
  unfold F₂
  rw [show x-a-a = x-2*a by ring]
  push_cast
  ring

theorem deriv₄ (a x : ℝ) (hx : 0 < x) : HasDerivAt (F₄ a) (-2 * F₃ a (x-a)) x := by
  apply ((deriv₃ a x hx).fun_add
    ((truncated_deriv x (3*a) 3 (by decide)).const_mul (2/3))).congr_deriv
  unfold F₃
  rw [show x-a-2*a = x-3*a by ring]
  push_cast
  ring

theorem deriv₅ (a x : ℝ) (hx : 0 < x) : HasDerivAt (F a) (-2 * F₄ a (x-a)) x := by
  apply ((deriv₄ a x hx).fun_add
    ((truncated_deriv x (4*a) 4 (by decide)).const_mul (-4/15))).congr_deriv
  unfold F₄
  rw [show x-a-3*a = x-4*a by ring]
  push_cast
  ring

theorem history {a t : ℝ} (ha : 0 ≤ a) (ht : t ≤ 0) :
    F₁ t = 1 ∧ F₂ a t = 1 ∧ F₃ a t = 1 ∧ F₄ a t = 1 ∧ F a t = 1 := by
  simp [F,F₄,F₃,F₂,F₁,max_eq_left ht, max_eq_left (show t-a ≤ 0 by linarith),
    max_eq_left (show t-2*a ≤ 0 by linarith), max_eq_left (show t-3*a ≤ 0 by linarith),
    max_eq_left (show t-4*a ≤ 0 by linarith)]

/-- The mean value theorem on a nonnegative time interval, with a constant
history for earlier times. -/
theorem delay_antitone {a b : ℝ} {f g : ℝ → ℝ}
    (h₀ : ∀ x, x ≤ 0 → f x = 1) (hc : Continuous f)
    (hd : ∀ x, 0 < x → HasDerivAt f (-2*g (x-a)) x)
    (hg : ∀ t, t ≤ b-a → 0 < g t) :
    ∀ x y, x ≤ y → y ≤ b → f y ≤ f x := by
  intro x y hxy hy
  by_cases hy₀ : y ≤ 0
  · rw [h₀ x (hxy.trans hy₀), h₀ y hy₀]
  have hx : f (max 0 x) = f x := by
    rcases le_total 0 x with h|h
    · rw [max_eq_right h]
    · rw [max_eq_left h, h₀ 0 le_rfl, h₀ x h]
  rw [← hx]
  rcases (max_le (le_of_not_ge hy₀) hxy).eq_or_lt with e|h
  · rw [e]
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f (fun t => -2*g (t-a))
    h hc.continuousOn (fun t ht => hd t (lt_of_le_of_lt (le_max_left _ _) ht.1))
  have hgt := hg (t-a) (sub_le_sub (ht.2.le.trans hy) le_rfl)
  have hprod := (eq_div_iff (sub_pos.mpr h).ne').mp he
  nlinarith [mul_pos hgt (sub_pos.mpr h)]

/-- Rational lower bounds for the endpoints of the five stages.
The linear term of the fifth is retained since its size controls the
geometric sum in the final recurrence. -/
theorem endpoints {a : ℝ} (ha : 0 ≤ 4/19 - a) (hb : 4/19 - a ≤ 1/40) :
    0 < F₁ (1-4*a) ∧ 0 < F₂ a (1-3*a) ∧ 0 < F₃ a (1-2*a) ∧
    0 < F₄ a (1-a) ∧ 721/12380495 + (4/5)*(4/19 - a) ≤ F a 1 := by
  let u := 4/19 - a
  have hu : 0 ≤ u := ha
  have hU : u ≤ 1/40 := hb
  have u₂ := pow_le_pow_left₀ hu hU 2
  have u₃ := pow_le_pow_left₀ hu hU 3
  have u₄ := pow_le_pow_left₀ hu hU 4
  have z₂ := pow_nonneg hu 2
  have z₃ := pow_nonneg hu 3
  have z₄ := pow_nonneg hu 4
  have t₂ := mul_le_mul_of_nonneg_right hU hu
  have t₅ := mul_le_mul_of_nonneg_right u₄ hu
  unfold u at *
  unfold F F₄ F₃ F₂ F₁
  repeat rw [max_eq_right (by linarith only [ha, hb] : (0:ℝ) ≤ _)]
  refine ⟨?_,?_,?_,?_,?_⟩
  · linarith only [hb]
  · linarith only [hb, z₂]
  · linarith only [ha, z₂, u₃]
  · linarith only [ha, u₂, u₃, z₄]
  · linarith only [ha, t₂, z₃, z₄, t₅]

theorem cont₁ : Continuous F₁ := by unfold F₁; fun_prop
theorem cont₂ (a : ℝ) : Continuous (F₂ a) := by unfold F₂ F₁; fun_prop
theorem cont₃ (a : ℝ) : Continuous (F₃ a) := by unfold F₃ F₂ F₁; fun_prop
theorem cont₄ (a : ℝ) : Continuous (F₄ a) := by unfold F₄ F₃ F₂ F₁; fun_prop
theorem cont (a : ℝ) : Continuous (F a) := by unfold F F₄ F₃ F₂ F₁; fun_prop

theorem antitone {a : ℝ} (ha : 0 ≤ 4/19 - a) (hb : 4/19 - a ≤ 1/40) :
    ∀ x y, x ≤ y → y ≤ 1 → F a y ≤ F a x := by
  obtain ⟨e₁,e₂,e₃,e₄,_⟩ := endpoints ha hb
  have h : 0 ≤ a := by linarith
  have p₁ : ∀ t, t ≤ 1-4*a → 0 < F₁ t := by
    intro t ht
    unfold F₁ at *
    exact e₁.trans_le (by gcongr)
  have p₂ : ∀ t, t ≤ 1-3*a → 0 < F₂ a t := by
    intro t ht
    exact e₂.trans_le <| delay_antitone (fun _ hx => (history h hx).2.1)
      (cont₂ a) (deriv₂ a) (fun z hz => p₁ z (by linarith)) t (1-3*a) ht le_rfl
  have p₃ : ∀ t, t ≤ 1-2*a → 0 < F₃ a t := by
    intro t ht
    exact e₃.trans_le <| delay_antitone (fun _ hx => (history h hx).2.2.1)
      (cont₃ a) (deriv₃ a) (fun z hz => p₂ z (by linarith)) t (1-2*a) ht le_rfl
  have p₄ : ∀ t, t ≤ 1-a → 0 < F₄ a t := by
    intro t ht
    exact e₄.trans_le <| delay_antitone (fun _ hx => (history h hx).2.2.2.1)
      (cont₄ a) (deriv₄ a) (fun z hz => p₃ z (by linarith)) t (1-a) ht le_rfl
  exact delay_antitone (fun _ hx => (history h hx).2.2.2.2) (cont a) (deriv₅ a) p₄

theorem decrement {a x y z : ℝ} (ha : 0 ≤ 4/19 - a) (hb : 4/19 - a ≤ 1/40)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y-a ≤ z) (hz : z ≤ 1) :
    2 * (y-x) * F a z ≤ F a x - F a y := by
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope (F a) (fun t => -2*F₄ a (t-a))
    hxy (cont a).continuousOn (fun t ht => deriv₅ a t (hx.trans_lt ht.1))
  have h₁ : F a z ≤ F₄ a (t-a) := by
    apply (antitone ha hb (t-a) z ((sub_le_sub ht.2.le le_rfl).trans hyz) hz).trans
    unfold F
    have h : 0 ≤ max 0 (t-a-4*a) := le_max_left _ _
    linarith [pow_nonneg h 5]
  have h₂ := (eq_div_iff (sub_pos.mpr hxy).ne').mp he
  linarith [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hxy.le)]

end Ratio.Analytic
