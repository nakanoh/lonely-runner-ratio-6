module
public import Ratio.MeasureIntervals

@[expose] public section
noncomputable section

namespace Ratio.Removal
open Set MeasureTheory

/-! Deleting any finite family of closed intervals incurs at most one
additional discrepancy term per deletion. No disjointness assumption
on the deleted intervals is needed. -/

def remaining {ι : Type*} (L R : ι → ℝ) (s : Finset ι) (a b : ℝ) : Set ℝ :=
  {t | t ∈ Ioo a b ∧ ∀ z ∈ s, t ∉ Icc (L z) (R z)}

theorem remaining_finite {ι : Type*} (L R : ι → ℝ) (s : Finset ι) (a b : ℝ) :
    volume (remaining L R s a b) ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ h => h.1) (measure_Ioo_lt_top (a := a) (b := b)).ne

theorem remaining_split {ι : Type*} [DecidableEq ι] (L R : ι → ℝ) (s : Finset ι)
    (a b : ℝ) {z : ι} (hz : z ∈ s) (hmin : ∀ w ∈ s, L z ≤ L w) :
    remaining L R s a b =
    Ioo a (min b (L z)) ∪ remaining L R (s.erase z) (max a (R z)) b := by
  ext t
  constructor
  · rintro ⟨⟨ha,hb⟩, h⟩
    rcases lt_or_ge t (L z) with hlt|hle
    · exact Or.inl ⟨ha, lt_min hb hlt⟩
    have hr : R z < t := lt_of_not_ge (fun hu => h z hz ⟨hle,hu⟩)
    exact Or.inr ⟨⟨max_lt ha hr, hb⟩, fun w hw => h w (Finset.mem_erase.mp hw).2⟩
  · rintro (⟨ha,hb⟩ | ⟨⟨ha,hb⟩, h⟩)
    · obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hb
      exact ⟨⟨ha,h₁⟩, fun w hw hm => (h₂.trans_le (hmin w hw)).not_ge hm.1⟩
    · obtain ⟨h₁,h₂⟩ := max_lt_iff.mp ha
      refine ⟨⟨h₁,hb⟩, fun w hw hm => ?_⟩
      by_cases heq : w = z
      · subst w
        exact h₂.not_ge hm.2
      exact h w (Finset.mem_erase.mpr ⟨heq,hw⟩) hm

/-- Bound the discrepancy on the complement of finitely many intervals
by cutting at the smallest left endpoint at each step. -/
theorem remaining_bound (B : Set ℝ) (p E : ℝ)
    (H : ∀ a b : ℝ, volume.real (Ioo a b ∩ B) ≤ p * volume.real (Ioo a b) + E)
    {ι : Type*} (L R : ι → ℝ) (s : Finset ι)
    (h : ∀ z ∈ s, L z ≤ R z) (a b : ℝ) :
    volume.real (remaining L R s a b ∩ B) ≤
      p * volume.real (remaining L R s a b) + ((s.card : ℝ)+1)*E := by
  classical
  induction s using Finset.strongInductionOn generalizing a b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with hs|hs
    · subst s
      have hempty : remaining L R ∅ a b = Ioo a b := by ext; simp [remaining]
      simpa [hempty] using H a b
    obtain ⟨z, hz, hmin⟩ := Finset.exists_min_image s L hs
    have hd : Disjoint (Ioo a (min b (L z)))
        (remaining L R (s.erase z) (max a (R z)) b) := by
      apply disjoint_left.mpr
      intro t ht ht'
      have h₁ := (lt_min_iff.mp ht.2).2
      have h₂ := (max_lt_iff.mp ht'.1.1).2
      exact h₂.not_ge (h₁.le.trans (h z hz))
    have card : ((s.erase z).card : ℝ) + 1 = s.card := by
      exact_mod_cast Finset.card_erase_add_one hz
    have hr := ih _ (Finset.erase_ssubset hz)
      (fun _ hw => h _ (Finset.mem_erase.mp hw).2) (max a (R z)) b
    rw [card] at hr
    rw [remaining_split L R s a b hz hmin, union_inter_distrib_right,
      measureReal_union' hd measurableSet_Ioo measure_Ioo_lt_top.ne
        (remaining_finite _ _ _ _ _)]
    refine (measureReal_union_le _ _).trans ?_
    linarith [H a (min b (L z))]

/-- Survivors of the first j speeds in the observation window. -/
def survive (v s : ℕ → ℝ) (p T : ℝ) (j : ℕ) : Set ℝ :=
  {t | t ∈ Ioo 0 T ∧ ∀ l < j, t ∉ hits (v l) (s l) p}

theorem survive_finite (v s : ℕ → ℝ) (p T : ℝ) (j : ℕ) :
    volume (survive v s p T j) ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ h => h.1) (measure_Ioo_lt_top (a := 0) (b := T)).ne

theorem survive_zero (v s : ℕ → ℝ) (p T : ℝ) :
    survive v s p T 0 = Ioo 0 T := by
  ext; simp [survive]

theorem survive_antitone (v s : ℕ → ℝ) (p T : ℝ) : Antitone (survive v s p T) := by
  intro i j hij t ht
  exact ⟨ht.1, fun l hl => ht.2 l (hl.trans_le hij)⟩

theorem survive_succ (v s : ℕ → ℝ) (p T : ℝ) (i : ℕ) :
    survive v s p T (i+1) = survive v s p T i \ hits (v i) (s i) p := by
  ext t
  constructor
  · rintro ⟨ht,h⟩
    exact ⟨⟨ht, fun l hl => h l (Nat.lt_succ_of_lt hl)⟩, h i (Nat.lt_succ_self _)⟩
  · rintro ⟨⟨ht,h⟩,hn⟩
    refine ⟨ht, fun l hl => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with hlt|heq
    · exact h l hlt
    · exact heq.symm ▸ hn

def cells (v s : ℕ → ℝ) (T : ℝ) (j : ℕ) : Finset (Σ _ : ℕ, ℤ) :=
  (Finset.range j).sigma (fun i => periods (0*v i+s i) (T*v i+s i))

theorem cells_le {v : ℕ → ℝ} (s : ℕ → ℝ) {T : ℝ} (hT : 0 ≤ T) {j : ℕ}
    (hv : ∀ i < j, 0 < v i) :
    ((cells v s T j).card : ℝ) ≤ T * ∑ l ∈ Finset.range j, v l + 2 * (j:ℝ) := by
  unfold cells
  rw [Finset.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ l ∈ Finset.range j, (T*v l + 2) := by
      refine Finset.sum_le_sum (fun l hl => ?_)
      have h0 := hv l (Finset.mem_range.mp hl)
      have h : 0*v l+s l ≤ T*v l+s l := by gcongr
      exact (periods_le h).trans (le_of_eq (by ring))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_comm (j:ℝ)]

theorem survive_eq_remaining {v : ℕ → ℝ} (s : ℕ → ℝ) {p : ℝ} (hp' : p ≤ 1)
    (T : ℝ) {j : ℕ} (hv : ∀ i < j, 0 < v i) :
    survive v s p T j = remaining
      (fun z => left (v z.1) (s z.1) z.2)
      (fun z => right (v z.1) (s z.1) p z.2) (cells v s T j) 0 T := by
  ext t
  constructor
  · rintro ⟨ht,h⟩
    refine ⟨ht, fun z hz hm => ?_⟩
    have hi := Finset.mem_range.mp (Finset.mem_sigma.mp hz).1
    exact h z.1 hi ⟨z.2, (hit_iff (hv z.1 hi) z.2).mp hm⟩
  · rintro ⟨ht,h⟩
    refine ⟨ht, fun i hi => ?_⟩
    rintro ⟨z,hz⟩
    exact h ⟨i,z⟩ (Finset.mem_sigma.mpr
      ⟨Finset.mem_range.mpr hi, period_mem (hv i hi) hp' ht hz⟩)
        ((hit_iff (hv i hi) z).mpr hz)

theorem survive_bound {v : ℕ → ℝ} (s : ℕ → ℝ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {T : ℝ} (hT : 0 ≤ T) {j : ℕ} (hv : ∀ l < j, 0 < v l) {V : ℝ} (hV : 0 < V)
    (S : ℝ) :
    volume.real (survive v s p T j ∩ hits V S p) ≤
      p * volume.real (survive v s p T j) +
        (T * ∑ l ∈ Finset.range j, v l + 2 * (j:ℝ) + 1) * (p*(1-p)/V) := by
  rw [survive_eq_remaining s hp' T hv]
  refine (remaining_bound _ _ _ (hit_interval hp hp' hV S) _ _ _ ?_ _ _).trans ?_
  · intro z hz
    have hi := Finset.mem_range.mp (Finset.mem_sigma.mp hz).1
    unfold left right
    exact div_le_div_of_nonneg_right (by linarith) (hv z.1 hi).le
  · have h0 := div_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) hV.le
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (add_le_add (cells_le s hT hv) le_rfl) h0)

/-- A later speed can only remove points from the survivors of every earlier prefix. -/
theorem survive_step {v : ℕ → ℝ} (s : ℕ → ℝ) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    {T : ℝ} (hT : 0 ≤ T) {i j : ℕ} (hji : j ≤ i) (hv : ∀ l ≤ i, 0 < v l) :
    volume.real (survive v s p T i) - volume.real (survive v s p T (i+1)) ≤
      p * volume.real (survive v s p T j) +
        (T * ∑ l ∈ Finset.range j, v l + 2 * (j:ℝ) + 1) * (p*(1-p)/v i) := by
  rw [survive_succ]
  have heq := measureReal_sdiff_add_inter
    (hits_measurable (s := s i) (p := p) (hv i le_rfl)) (survive_finite v s p T i)
  rw [← heq, add_sub_cancel_left]
  have hsub : survive v s p T i ∩ hits (v i) (s i) p ⊆
      survive v s p T j ∩ hits (v i) (s i) p :=
    fun _ ht => ⟨survive_antitone v s p T hji ht.1, ht.2⟩
  refine (measureReal_mono hsub
    (measure_ne_top_of_subset inter_subset_left (survive_finite v s p T j))).trans ?_
  exact survive_bound s hp hp' hT (fun l hl => hv l (hl.le.trans hji)) (hv i le_rfl) (s i)

end Ratio.Removal
