import Canon.Port.Crosscut
import Canon.Topology.Plane.JordanCurve.Sanity
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Convex.Segment
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Tests for crosscuts of the closed unit disc
-/

noncomputable section

open Set Metric

namespace Port.DiscCrosscutTest

/-- Every chord between two different points of the circle is a crosscut. -/
theorem isDiscCrosscut_chord {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) :
    IsDiscCrosscut fun t : ℝ ↦ (1 - t) • a + t • b where
  continuousOn := by fun_prop
  injOn := by
    intro s _ t _ h
    have h' : (1 - (s : ℂ)) * a + (s : ℂ) * b = (1 - (t : ℂ)) * a + (t : ℂ) * b := by
      simpa [Complex.real_smul] using h
    have h'' : ((s : ℂ) - t) * (b - a) = 0 := by linear_combination h'
    rcases mul_eq_zero.1 h'' with h3 | h3
    · exact_mod_cast sub_eq_zero.1 h3
    · exact absurd (sub_eq_zero.1 h3).symm hab
  left_mem_sphere := by simpa using ha
  right_mem_sphere := by simpa using hb
  mapsTo_ball := by
    intro t ht
    have hs := (strictConvex_closedBall ℝ (0 : ℂ) 1) (mem_closedBall_zero_iff.2 ha.le)
      (mem_closedBall_zero_iff.2 hb.le) hab (show (0 : ℝ) < 1 - t by linarith [ht.2]) ht.1
      (show (1 - t) + t = 1 by ring)
    rwa [interior_closedBall _ one_ne_zero] at hs

/-- The horizontal diameter is a crosscut. -/
theorem isDiscCrosscut_diameter : IsDiscCrosscut fun t : ℝ ↦ ((2 * t - 1 : ℝ) : ℂ) := by
  have h := isDiscCrosscut_chord (a := -1) (b := 1) (by simp) (by simp) (by norm_num)
  convert h using 2 with t
  simp [Complex.real_smul]
  ring

/-- The image of the open parameter interval of a chord is the open segment between its ends. -/
theorem image_Ioo_chord (a b : ℂ) :
    (fun t : ℝ ↦ (1 - t) • a + t • b) '' Ioo 0 1 = openSegment ℝ a b :=
  (openSegment_eq_image ℝ a b).symm

/-- A crosscut may bend: the parabolic arc through `(2t - 1, t(1 - t))` is one, and it is not
straight. -/
theorem isDiscCrosscut_bent :
    IsDiscCrosscut fun t : ℝ ↦ (⟨2 * t - 1, t * (1 - t)⟩ : ℂ) where
  continuousOn := by
    have : Continuous fun t : ℝ ↦
        ((2 * t - 1 : ℝ) : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * Complex.I := by fun_prop
    convert this.continuousOn using 2 with t
    apply Complex.ext <;> simp
  injOn := by
    intro s _ t _ h
    have := congrArg Complex.re h
    simp only at this
    linarith
  left_mem_sphere := by
    simp [Complex.norm_def, Complex.normSq_apply]
  right_mem_sphere := by
    norm_num [Complex.norm_def, Complex.normSq_apply]
  mapsTo_ball := by
    intro t ⟨h0, h1⟩
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
    nlinarith [mul_pos h0 (sub_pos.2 h1), sq_nonneg (2 * t - 1)]

/-- A crosscut may have a corner: two segments meeting at `I / 2` make one. -/
theorem isDiscCrosscut_corner :
    IsDiscCrosscut fun t : ℝ ↦
      ((2 * t - 1 : ℝ) : ℂ) + (((1 - |2 * t - 1|) / 2 : ℝ) : ℂ) * Complex.I where
  continuousOn := by fun_prop
  injOn := by
    intro s _ t _ h
    have := congrArg Complex.re h
    simp at this
    linarith
  left_mem_sphere := by norm_num
  right_mem_sphere := by norm_num
  mapsTo_ball := by
    intro t ⟨h0, h1⟩
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_add_mul_I]
    have hs : |2 * t - 1| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    nlinarith [sq_abs (2 * t - 1), abs_nonneg (2 * t - 1)]

/-- The two ends of a crosscut are different. -/
theorem left_ne_right {γ : ℝ → ℂ} (h : IsDiscCrosscut γ) : γ 0 ≠ γ 1 := fun he ↦
  zero_ne_one (h.injOn (by simp) (by simp) he)

/-- A crosscut stays in the closed disc and meets the circle exactly at its two ends. -/
theorem image_inter_sphere {γ : ℝ → ℂ} (h : IsDiscCrosscut γ) :
    γ '' Icc 0 1 ⊆ closedBall 0 1 ∧ γ '' Icc 0 1 ∩ sphere 0 1 = {γ 0, γ 1} := by
  have key : ∀ t ∈ Icc (0 : ℝ) 1, t = 0 ∨ t = 1 ∨ γ t ∈ ball (0 : ℂ) 1 := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact Or.inl h0.symm
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (h.mapsTo_ball ⟨h0, h1⟩))
  refine ⟨?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    rcases key t ht with rfl | rfl | hb
    · exact sphere_subset_closedBall h.left_mem_sphere
    · exact sphere_subset_closedBall h.right_mem_sphere
    · exact ball_subset_closedBall hb
  · rintro _ ⟨⟨t, ht, rfl⟩, hs⟩
    rcases key t ht with rfl | rfl | hb
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ rfl
    · exact absurd (mem_sphere.1 hs) (mem_ball.1 hb).ne
  · rintro _ (rfl | rfl)
    · exact ⟨⟨0, by simp, rfl⟩, h.left_mem_sphere⟩
    · exact ⟨⟨1, by simp, rfl⟩, h.right_mem_sphere⟩

/-- Traversed backwards, a crosscut is a crosscut. -/
theorem reverse {γ : ℝ → ℂ} (h : IsDiscCrosscut γ) :
    IsDiscCrosscut fun t ↦ γ (1 - t) where
  continuousOn := h.continuousOn.comp (by fun_prop) fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  injOn := fun s hs t ht he ↦ by
    have := h.injOn ⟨by linarith [hs.2], by linarith [hs.1]⟩
      ⟨by linarith [ht.2], by linarith [ht.1]⟩ he
    linarith
  left_mem_sphere := by simpa using h.right_mem_sphere
  right_mem_sphere := by simpa using h.left_mem_sphere
  mapsTo_ball := fun t ht ↦ h.mapsTo_ball ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Values outside the closed parameter interval play no role. -/
theorem congr {γ δ : ℝ → ℂ} (h : IsDiscCrosscut γ) (he : EqOn γ δ (Icc 0 1)) :
    IsDiscCrosscut δ where
  continuousOn := h.continuousOn.congr fun t ht ↦ (he ht).symm
  injOn := (he.injOn_iff).1 h.injOn
  left_mem_sphere := he (show (0 : ℝ) ∈ Icc 0 1 by simp) ▸ h.left_mem_sphere
  right_mem_sphere := he (show (1 : ℝ) ∈ Icc 0 1 by simp) ▸ h.right_mem_sphere
  mapsTo_ball := h.mapsTo_ball.congr (he.mono Ioo_subset_Icc_self)

/-- The image of a crosscut is a crosscut of the unit circle in the sense of arcs in the inside of
a Jordan curve, and each of those is the image of a crosscut. -/
theorem schoenflies_isCrosscut_iff {P : Set ℂ} {a b : ℂ} :
    Schoenflies.IsCrosscut (sphere (0 : ℂ) 1) P a b ↔
      ∃ γ, IsDiscCrosscut γ ∧ γ '' Icc 0 1 = P ∧ γ 0 = a ∧ γ 1 = b := by
  constructor
  · rintro ⟨⟨p, hpc, hpi, hpr, hp0, hp1⟩, ha, hb, hin⟩
    rw [Schoenflies.ins_unitCircle] at hin
    refine ⟨IccExtend zero_le_one p, ⟨hpc.Icc_extend'.continuousOn, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro s hs t ht h
      rw [IccExtend_of_mem _ _ hs, IccExtend_of_mem _ _ ht] at h
      exact congrArg Subtype.val (hpi h)
    · rw [IccExtend_left]; exact hp0.symm ▸ ha
    · rw [IccExtend_right]; exact hp1.symm ▸ hb
    · intro t ht
      rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self ht)]
      refine hin ⟨hpr ▸ mem_range_self _, ?_⟩
      rintro (h | h)
      · exact ht.1.ne' (congrArg Subtype.val (hpi (h.trans hp0.symm)))
      · exact ht.2.ne (congrArg Subtype.val (hpi (h.trans hp1.symm)))
    · rw [← hpr]
      ext z
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨t, ht⟩, (IccExtend_of_mem _ _ ht).symm⟩
      · rintro ⟨⟨t, ht⟩, rfl⟩
        exact ⟨t, ht, IccExtend_of_mem _ _ ht⟩
    · rw [IccExtend_left]; exact hp0
    · rw [IccExtend_right]; exact hp1
  · rintro ⟨γ, h, rfl, rfl, rfl⟩
    refine ⟨⟨fun t ↦ γ t, h.continuousOn.domRestrict, h.injOn.injective, ?_, by simp, by simp⟩,
      h.left_mem_sphere, h.right_mem_sphere, ?_⟩
    · ext z
      simp
    · rw [Schoenflies.ins_unitCircle]
      rintro _ ⟨⟨t, ht, rfl⟩, hne⟩
      refine h.mapsTo_ball ⟨ht.1.lt_of_ne ?_, ht.2.lt_of_ne ?_⟩
      · rintro rfl; exact hne (mem_insert _ _)
      · rintro rfl; exact hne (mem_insert_of_mem _ rfl)

/-- An arc along the circle is no crosscut. -/
theorem not_isDiscCrosscut_halfCircle :
    ¬ IsDiscCrosscut fun t : ℝ ↦ Complex.exp ((Real.pi * t : ℝ) * Complex.I) := fun h ↦ by
  have := h.mapsTo_ball (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by norm_num)
  rw [mem_ball_zero_iff, Complex.norm_exp_ofReal_mul_I] at this
  exact lt_irrefl _ this

/-- A loop in the disc based at a point of the circle is no crosscut, though it is injective
between its ends. -/
theorem not_isDiscCrosscut_loop :
    ¬ IsDiscCrosscut fun t : ℝ ↦
      ((1 - t * (1 - t) : ℝ) : ℂ) + ((t * (1 - t) * (t - 1 / 2) : ℝ) : ℂ) * Complex.I := fun h ↦
  left_ne_right h (by simp)

/-- The radius from the centre to the point `1` is no crosscut. -/
theorem not_isDiscCrosscut_radius : ¬ IsDiscCrosscut fun t : ℝ ↦ (t : ℂ) := fun h ↦ by
  simpa using h.left_mem_sphere

/-- The radius from the point `1` to the centre is no crosscut. -/
theorem not_isDiscCrosscut_radius_reverse :
    ¬ IsDiscCrosscut fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) := fun h ↦ by
  simpa using h.right_mem_sphere

/-- A path that jumps to the circle at its last parameter is no crosscut. -/
theorem not_isDiscCrosscut_jump :
    ¬ IsDiscCrosscut fun t : ℝ ↦ if t = 1 then Complex.I else ((t - 1 : ℝ) : ℂ) := fun h ↦ by
  have hc : IsClosed (Icc (0 : ℝ) 1 ∩
      (fun t : ℝ ↦ if t = 1 then Complex.I else ((t - 1 : ℝ) : ℂ)) ⁻¹'
        {z : ℂ | z.im = 0}) :=
    h.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_eq Complex.continuous_im continuous_const)
  have hsub : Ico (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 ∩
      (fun t : ℝ ↦ if t = 1 then Complex.I else ((t - 1 : ℝ) : ℂ)) ⁻¹'
        {z : ℂ | z.im = 0} :=
    fun t ht ↦ ⟨Ico_subset_Icc_self ht, by simp [ht.2.ne]⟩
  have h1 := closure_minimal hsub hc
  rw [closure_Ico zero_ne_one] at h1
  simpa using (h1 (show (1 : ℝ) ∈ Icc 0 1 by simp)).2

/-- A path that jumps across the middle of the diameter is no crosscut. -/
theorem not_isDiscCrosscut_gap :
    ¬ IsDiscCrosscut fun t : ℝ ↦ if t ≤ 1 / 2 then ((t - 1 : ℝ) : ℂ) else (t : ℂ) := fun h ↦ by
  set γ : ℝ → ℂ := fun t ↦ if t ≤ 1 / 2 then ((t - 1 : ℝ) : ℂ) else (t : ℂ)
  have hc : ContinuousOn (fun t ↦ (γ t).re) (Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn h.continuousOn
  have h0 : (0 : ℝ) ∈ Icc ((γ 0).re) ((γ 1).re) := by
    norm_num [γ]
  obtain ⟨t, ht, hz⟩ := intermediate_value_Icc zero_le_one hc h0
  simp only [γ] at hz
  split_ifs at hz with h2
  · simp at hz; linarith
  · simp at hz; linarith [ht.1]

end Port.DiscCrosscutTest

end
