import Canon.Skein.Surface.ArcCurve

noncomputable section

namespace BigonBetweenWidening

open Set Topology Real unitInterval

local notation "D²" => Metric.closedBall (0 : ℂ) 1

/-- The upper half circle `t ↦ exp(iπt)`, from `1` to `-1`.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
def upper : C(I, ℂ) :=
  ⟨fun t => Complex.exp (((π * t : ℝ) : ℂ) * Complex.I), by fun_prop⟩

/-- The lower half circle `t ↦ exp(-iπt)`, from `1` to `-1`.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
def lower : C(I, ℂ) :=
  ⟨fun t => Complex.exp (((-(π * t) : ℝ) : ℂ) * Complex.I), by fun_prop⟩

/-- The angle `πt` of `t ∈ [0, 1]` lies in `[0, π]`.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem angle_mem (t : I) : π * t ∈ Icc 0 π :=
  ⟨mul_nonneg pi_pos.le t.2.1, mul_le_of_le_one_right pi_pos.le t.2.2⟩

/-- `t ↦ cos(πt)` is injective on `[0, 1]`.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem cos_injective {s t : I} (h : cos (π * s) = cos (π * t)) : s = t :=
  Subtype.ext (mul_left_cancel₀ pi_pos.ne' (injOn_cos (angle_mem s) (angle_mem t) h))

/-- The upper half circle is an embedding of `[0, 1]`.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem isEmbedding_upper : IsEmbedding upper :=
  (upper.continuous.isClosedEmbedding fun s t h => cos_injective (by
    have := congrArg Complex.re h
    simp only [upper, ContinuousMap.coe_mk, Complex.exp_ofReal_mul_I_re] at this
    exact this)).isEmbedding

/-- The lower half circle is an embedding of `[0, 1]`.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem isEmbedding_lower : IsEmbedding lower :=
  (lower.continuous.isClosedEmbedding fun s t h => cos_injective (by
    have := congrArg Complex.re h
    simp only [lower, ContinuousMap.coe_mk, Complex.exp_ofReal_mul_I_re, cos_neg] at this
    exact this)).isEmbedding

/-- A point `exp(iθ)` lies on the unit circle.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem exp_mem_sphere (θ : ℝ) : Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, Complex.norm_exp_ofReal_mul_I]

/-- If `sin(πt) = 0` for `t ∈ [0, 1]` then `t` is an end of `[0, 1]`.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem eq_zero_or_one_of_sin {t : I} (h : sin (π * t) = 0) : t = 0 ∨ t = 1 := by
  rcases t.2.2.lt_or_eq with h1 | h1
  · left
    have hpi := pi_pos
    have h0 := t.2.1
    have := (sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h
    exact Subtype.ext ((mul_eq_zero.1 this).resolve_left hpi.ne')
  · exact Or.inr (Subtype.ext h1)

/-- The two half circles meet only at their common ends `1 = upper 0` and `-1 = upper 1`.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem range_inter : range upper ∩ range lower = {upper 0, upper 1} := by
  have hpi := pi_pos
  have e0 : upper 0 = lower 0 := by simp [upper, lower]
  have e1 : upper 1 = lower 1 := by
    exact Complex.ext (by simp [upper, lower]) (by simp [upper, lower])
  ext z
  constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have hi := congrArg Complex.im ht
    simp only [upper, lower, ContinuousMap.coe_mk, Complex.exp_ofReal_mul_I_im, sin_neg] at hi
    have hs := sin_nonneg_of_mem_Icc (angle_mem s)
    have ht' := sin_nonneg_of_mem_Icc (angle_mem t)
    rcases eq_zero_or_one_of_sin (show sin (π * s) = 0 by linarith) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨mem_range_self _, e0 ▸ mem_range_self _⟩
    · exact ⟨mem_range_self _, e1 ▸ mem_range_self _⟩

/-- The boundary circle of the disc is the union of the two half circles.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem image_boundary :
    ((↑) : D² → ℂ) '' {z | ‖(z : ℂ)‖ = 1} = range upper ∪ range lower := by
  have hpi := pi_pos
  ext z
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : (z : ℂ) = Complex.exp (((Complex.arg z : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (z : ℂ)]
      rw [show ‖(z : ℂ)‖ = 1 from hz, Complex.ofReal_one, one_mul]
    have h1 := Complex.neg_pi_lt_arg (z : ℂ)
    have h2 := Complex.arg_le_pi (z : ℂ)
    rcases le_or_gt 0 (Complex.arg z) with h | h
    · refine Or.inl ⟨⟨Complex.arg z / π, div_nonneg h hpi.le, (div_le_one hpi).2 h2⟩, ?_⟩
      simp only [upper, ContinuousMap.coe_mk]
      rw [mul_div_cancel₀ _ hpi.ne']
      exact hz'.symm
    · refine Or.inr ⟨⟨-Complex.arg z / π, div_nonneg (by linarith) hpi.le,
        (div_le_one hpi).2 (by linarith)⟩, ?_⟩
      simp only [lower, ContinuousMap.coe_mk]
      rw [mul_div_cancel₀ _ hpi.ne', neg_neg]
      exact hz'.symm
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨⟨_, Metric.sphere_subset_closedBall (exp_mem_sphere _)⟩,
        mem_sphere_zero_iff_norm.1 (exp_mem_sphere _), rfl⟩
    · exact ⟨⟨_, Metric.sphere_subset_closedBall (exp_mem_sphere _)⟩,
        mem_sphere_zero_iff_norm.1 (exp_mem_sphere _), rfl⟩

/-- The closed unit disc is a bigon between the unit circle and itself.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem isBigonBetween_circle_circle :
    IsBigonBetween (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) D² := by
  have e0 : upper 0 = lower 0 := by simp [upper, lower]
  have e1 : upper 1 = lower 1 := by
    exact Complex.ext (by simp [upper, lower]) (by simp [upper, lower])
  refine ⟨(↑), IsEmbedding.subtypeVal, Subtype.range_coe, upper, lower, isEmbedding_upper,
    isEmbedding_lower, ?_, ?_, e0, e1, range_inter, image_boundary⟩
  · rintro _ ⟨t, rfl⟩; exact exp_mem_sphere _
  · rintro _ ⟨t, rfl⟩; exact exp_mem_sphere _

/-- The two curves are not transverse: their intersection, the whole circle, is not a discrete
set (a compact discrete set is finite, and the circle holds the infinite range of `upper`).
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem not_isDiscrete_inter :
    ¬ IsDiscrete (Metric.sphere (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1) := by
  intro h
  rw [inter_self] at h
  have hfin := (isCompact_sphere (0 : ℂ) 1).finite h
  have : Infinite I := Set.Icc.infinite zero_lt_one
  exact (infinite_range_of_injective isEmbedding_upper.injective)
    (hfin.subset (by rintro _ ⟨t, rfl⟩; exact exp_mem_sphere _))

/-- The witness together: the disc is a bigon between the circle and itself, and the two curves
meet in a set that is not discrete.
See more: frohman-kb-structure, §2, p.5, prose.
Catalogue: qt-def-bigon-between-two-properly-embedded-1-manifolds. -/
theorem isBigonBetween_outside_range :
    IsBigonBetween (Metric.sphere (0 : ℂ) 1) (Metric.sphere (0 : ℂ) 1) D² ∧
      ¬ IsDiscrete (Metric.sphere (0 : ℂ) 1 ∩ Metric.sphere (0 : ℂ) 1) :=
  ⟨isBigonBetween_circle_circle, not_isDiscrete_inter⟩

end BigonBetweenWidening
