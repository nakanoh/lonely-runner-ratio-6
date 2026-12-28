module
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section
noncomputable section

namespace Ratio.Removal

open Set MeasureTheory

/-! The length of the part of [z, z+p] to the left of x. -/
def pulse (p x : ℝ) (z : ℤ) : ℝ := min p (max (x - z) 0)

theorem pulse_mono {p x y : ℝ} (h : x ≤ y) (z : ℤ) :
    pulse p x z ≤ pulse p y z := by
  unfold pulse
  gcongr

theorem pulse_low {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    p * (x - ⌊x⌋) ≤ pulse p x ⌊x⌋ := by
  have h := Int.floor_le x
  unfold pulse
  refine le_min ?_ (le_trans ?_ (le_max_left _ _))
  · nlinarith [Int.lt_floor_add_one x]
  · nlinarith

theorem pulse_high {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x : ℝ) :
    pulse p x ⌊x⌋ ≤ p * (x - ⌊x⌋) + p * (1 - p) := by
  unfold pulse
  rw [max_eq_left (sub_nonneg.mpr (Int.floor_le x))]
  rcases le_total p (x - ⌊x⌋) with h|h
  · exact (min_le_left _ _).trans (by nlinarith)
  · exact (min_le_right _ _).trans (by nlinarith)

def periods (x y : ℝ) : Finset ℤ := Finset.Icc ⌊x⌋ ⌊y⌋

theorem periods_card {x y : ℝ} (h : x ≤ y) :
    ((periods x y).card : ℝ) = (⌊y⌋ : ℝ) + 1 - ⌊x⌋ := by
  have h' := Int.floor_mono h
  exact_mod_cast Int.card_Icc_of_le ⌊x⌋ ⌊y⌋ (by omega)

theorem periods_le {x y : ℝ} (h : x ≤ y) :
    ((periods x y).card : ℝ) ≤ y - x + 2 := by
  rw [periods_card h]
  linarith [Int.floor_le y, Int.lt_floor_add_one x]

/-- The two end cells together contribute excess at most p(1-p). -/
theorem pulse_sum {p x y : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (h : x ≤ y) :
    ∑ z ∈ periods x y, (pulse p y z - pulse p x z) ≤
      p * (y - x) + p * (1 - p) := by
  have hx : ⌊x⌋ ∈ periods x y := Finset.mem_Icc.mpr ⟨le_rfl, Int.floor_mono h⟩
  have hy : ⌊y⌋ ∈ periods x y := Finset.mem_Icc.mpr ⟨Int.floor_mono h, le_rfl⟩
  have lo : p * (x - ⌊x⌋) ≤ ∑ z ∈ periods x y, pulse p x z :=
    (pulse_low hp hp' x).trans (Finset.single_le_sum
      (f := pulse p x) (fun _ _ => le_min hp (le_max_right _ _)) hx)
  have card : (((periods x y).erase ⌊y⌋).card : ℝ) + 1 =
      ((periods x y).card : ℝ) := by exact_mod_cast Finset.card_erase_add_one hy
  rw [periods_card h] at card
  have full := Finset.sum_le_card_nsmul ((periods x y).erase ⌊y⌋) (pulse p y)
    p (fun _ _ => min_le_left _ _)
  rw [nsmul_eq_mul] at full
  rw [Finset.sum_sub_distrib, ← Finset.add_sum_erase _ (pulse p y) hy]
  linarith [pulse_high hp hp' y, congrArg (fun z : ℝ => z*p) card]

/-- A translated periodic hit condition (its closed intervals include both endpoints). -/
def hits (v s p : ℝ) : Set ℝ :=
  {t | ∃ z : ℤ, (z : ℝ) ≤ t * v + s ∧ t * v + s ≤ (z : ℝ) + p}

def left (v s : ℝ) (z : ℤ) : ℝ := ((z : ℝ) - s) / v
def right (v s p : ℝ) (z : ℤ) : ℝ := ((z : ℝ) + p - s) / v

theorem hit_iff {v s p t : ℝ} (hv : 0 < v) (z : ℤ) :
    t ∈ Icc (left v s z) (right v s p z) ↔
      (z : ℝ) ≤ t * v + s ∧ t * v + s ≤ (z : ℝ) + p := by
  rw [mem_Icc, left, right, div_le_iff₀ hv, le_div_iff₀ hv]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem hits_measurable {v s p : ℝ} (hv : 0 < v) : MeasurableSet (hits v s p) := by
  have : hits v s p = ⋃ z : ℤ, Icc (left v s z) (right v s p z) := by
    ext t
    simp only [hits, mem_ofPred_eq, mem_iUnion, hit_iff hv]
  rw [this]
  exact MeasurableSet.iUnion (fun _ => measurableSet_Icc)

theorem period_mem {v s p t a b : ℝ} {z : ℤ} (hv : 0 < v) (hp' : p ≤ 1)
    (ht : t ∈ Ioo a b) (hz : (z : ℝ) ≤ t * v + s ∧ t * v + s ≤ (z : ℝ) + p) :
    z ∈ periods (a * v + s) (b * v + s) := by
  refine Finset.mem_Icc.mpr ⟨Int.floor_le_iff.mpr ?_, Int.le_floor.mpr ?_⟩
  · linarith [mul_lt_mul_of_pos_right ht.1 hv, hz.2]
  · linarith [mul_lt_mul_of_pos_right ht.2 hv, hz.1]

theorem pulse_inter {p v : ℝ} (hv : 0 < v) (s : ℝ) (z : ℤ)
    {a b : ℝ} (hab : a ≤ b) :
    volume.real (Icc a b ∩ Icc (left v s z) (right v s p z)) * v ≤
      pulse p (b * v + s) z - pulse p (a * v + s) z := by
  rw [Icc_inter_Icc, Real.volume_real_Icc,
      max_mul_of_nonneg _ _ hv.le, zero_mul, sub_mul,
      min_mul_of_nonneg _ _ hv.le, max_mul_of_nonneg _ _ hv.le, left, right,
      div_mul_cancel₀ _ hv.ne', div_mul_cancel₀ _ hv.ne']
  refine max_le ?_ (sub_nonneg.mpr (pulse_mono
    (add_le_add_left (mul_le_mul_of_nonneg_right hab hv.le) s) z))
  have h₁ : min (b*v) ((z:ℝ)+p-s) + s - z ≤ pulse p (b*v+s) z := by
    apply le_min
    · linarith [min_le_right (b*v) ((z:ℝ)+p-s)]
    · apply le_trans _ (le_max_left _ _)
      linarith [min_le_left (b*v) ((z:ℝ)+p-s)]
  have h₂ : pulse p (a*v+s) z ≤ max (a*v) ((z:ℝ)-s) + s - z := by
    apply le_trans (min_le_right _ _) _
    apply max_le
    · linarith [le_max_left (a*v) ((z:ℝ)-s)]
    · linarith [le_max_right (a*v) ((z:ℝ)-s)]
  linarith

/-- Sharp single-interval discrepancy, valid for every phase. -/
theorem hit_interval {p v : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hv : 0 < v)
    (s a b : ℝ) :
    volume.real (Ioo a b ∩ hits v s p) ≤
      p * volume.real (Ioo a b) + p * (1-p) / v := by
  rcases le_total b a with h|h
  · rw [Ioo_eq_empty_of_le h, empty_inter, measureReal_empty, mul_zero, zero_add]
    exact div_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) hv.le
  let S := periods (a * v + s) (b * v + s)
  let f := fun z : ℤ => Icc a b ∩ Icc (left v s z) (right v s p z)
  have hsub : Ioo a b ∩ hits v s p ⊆ ⋃ z ∈ S, f z := by
    rintro t ⟨ht, z, hz⟩
    exact mem_iUnion₂.mpr ⟨z, period_mem hv hp' ht hz, Ioo_subset_Icc_self ht,
      (hit_iff hv z).mpr hz⟩
  have hfin : volume (⋃ z ∈ S, f z) ≠ ⊤ := by
    apply measure_ne_top_of_subset _ (measure_Icc_lt_top (a := a) (b := b)).ne
    intro t hmem
    obtain ⟨z, _, hz⟩ := mem_iUnion₂.mp hmem
    exact hz.1
  have hxy : a*v+s ≤ b*v+s := by gcongr
  rw [Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr h)]
  refine (measureReal_mono hsub hfin).trans ((measureReal_biUnion_finset_le S f).trans ?_)
  apply le_of_mul_le_mul_right _ hv
  rw [Finset.sum_mul, add_mul, div_mul_cancel₀ _ hv.ne']
  refine (Finset.sum_le_sum (fun z (_ : z ∈ S) => pulse_inter (p := p) hv s z h)).trans ?_
  exact (pulse_sum hp hp' hxy).trans (le_of_eq (by ring))

end Ratio.Removal
