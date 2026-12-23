import Canon.TangleGeneral.Slices.Proofs.Planes

/-!
# The height of a plane along a unit vector

For a unit vector `u`, the height of a plane is the squared length of the projection of `u` to
it.  Sliding a plane that does not contain `u` lowers the height to zero at time zero, and sliding
its orthogonal complement raises it to one.  The formula for the height along a slide gives the
time at which it is one half.

## Main definitions

* `TangleGeneral.PlaneSides.height u`: the height of planes.
* `TangleGeneral.PlaneSides.liftPlane u`: the slide of the orthogonal complement.
* `TangleGeneral.PlaneSides.halfTime`: the time at which a slide has height one half.

## Main results

* `TangleGeneral.PlaneSides.height_slidePlane`, `height_liftPlane`: the heights along slides.
-/

open Module ContinuousLinearMap HigherTangle

noncomputable section

namespace TangleGeneral.PlaneSides

open TangleGeneral.Slices (RegularPlane slidePlane)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {d : ℕ} {u : E}

/-- The height of a plane along a vector. -/
def height (u : E) : C(RealGrassmannian d E, ℝ) where
  toFun P := inner ℝ (P.1 u) u
  continuous_toFun :=
    (continuous_subtype_val.clm_apply continuous_const).inner continuous_const

/-- The rest of a unit vector has the squared length one minus the height. -/
theorem normSq_sub_apply {P : E →L[ℝ] E} (hP : IsStarProjection P) (hn : ‖u‖ = 1) :
    ‖u - P u‖ ^ 2 = 1 - inner ℝ (P u) u := by
  have h := inner_sub_apply_sub_smul hP u 0
  rw [zero_smul, sub_zero, inner_sub_left, real_inner_self_eq_norm_sq, hn] at h
  linarith

/-- The height is the squared length of the projection. -/
theorem inner_apply_self {P : E →L[ℝ] E} (hP : IsStarProjection P) (u : E) :
    inner ℝ (P u) u = ‖P u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, starProjection_inner_left hP,
    starProjection_inner_left hP, starProjection_apply_apply hP]

/-- Heights are not negative. -/
theorem height_nonneg (u : E) (P : RealGrassmannian d E) : 0 ≤ height u P :=
  (sq_nonneg _).trans_eq (inner_apply_self P.2.1 u).symm

/-- Heights are at most one. -/
theorem height_le_one (hn : ‖u‖ = 1) (P : RealGrassmannian d E) : height u P ≤ 1 := by
  have h := normSq_sub_apply P.2.1 hn
  change inner ℝ (P.1 u) u ≤ 1
  nlinarith [sq_nonneg ‖u - P.1 u‖]

/-- The planes of height zero are orthogonal to the vector. -/
theorem height_eq_zero_iff (P : RealGrassmannian d E) : height u P = 0 ↔ P.1 u = 0 := by
  change inner ℝ (P.1 u) u = 0 ↔ _
  rw [inner_apply_self P.2.1, sq_eq_zero_iff, norm_eq_zero]

/-- The planes of height one contain the vector. -/
theorem height_eq_one_iff (hn : ‖u‖ = 1) (P : RealGrassmannian d E) :
    height u P = 1 ↔ P.1 u = u := by
  have h := normSq_sub_apply P.2.1 hn
  constructor
  · intro h1
    change inner ℝ (P.1 u) u = 1 at h1
    rw [h1, sub_self, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at h
    exact h.symm
  · intro h1
    change inner ℝ (P.1 u) u = 1
    rw [h1, real_inner_self_eq_norm_sq, hn, one_pow]

/-- The height along a slide. -/
theorem inner_slideProj_apply_self {P : E →L[ℝ] E} (hP : IsStarProjection P) (hn : ‖u‖ = 1)
    (hu : P u ≠ u) (t : ℝ) :
    inner ℝ (slideProj P u t u) u = t ^ 2 * inner ℝ (P u) u * (1 - inner ℝ (P u) u) /
      (1 - inner ℝ (P u) u + (1 - t) ^ 2 * inner ℝ (P u) u) := by
  have hb := normSq_sub_apply hP hn
  have hb0 : ‖u - P u‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 fun hv => hu (sub_eq_zero.1 hv).symm)
  have hw0 : ‖u - t • P u‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_smul_apply_ne_zero hP hu t))
  have ha := inner_apply_self hP u
  set a := inner ℝ (P u) u with hadef
  have ha' : inner ℝ u (P u) = a := (real_inner_comm _ _).trans hadef.symm
  have hw : ‖u - t • P u‖ ^ 2 = 1 - 2 * t * a + t ^ 2 * a := by
    rw [norm_sub_sq_real, hn, inner_smul_right, ha', norm_smul, mul_pow, ← ha,
      Real.norm_eq_abs, sq_abs]
    ring
  rw [hb] at hb0
  rw [hw] at hw0
  have e : (1 - a + (1 - t) ^ 2 * a) = 1 - 2 * t * a + t ^ 2 * a := by ring
  rw [e, slideProj, sub_apply, add_apply, inner_sub_left, inner_add_left, spanProj_apply,
    spanProj_apply, inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
    inner_sub_left, real_inner_self_eq_norm_sq, hn, hb, hw, inner_sub_left,
    real_inner_self_eq_norm_sq, hn, inner_smul_left]
  simp only [RCLike.conj_to_real, ← hadef, one_pow]
  rw [inv_mul_cancel_left₀ hb0]
  set D := 1 - 2 * t * a + t ^ 2 * a with hD
  field_simp
  rw [hD]
  ring

/-- The height along the slide of a plane without the vector. -/
theorem height_slidePlane (hn : ‖u‖ = 1) (P : RegularPlane d u) (t : ℝ) :
    height u (slidePlane u (P, t)) = t ^ 2 * height u P.1 * (1 - height u P.1) /
      (1 - height u P.1 + (1 - t) ^ 2 * height u P.1) :=
  inner_slideProj_apply_self P.1.2.1 hn P.2 t

omit [FiniteDimensional ℝ E] in
/-- The complement does not fix a vector that the plane does not kill. -/
theorem one_sub_apply_ne {P : E →L[ℝ] E} (h : P u ≠ 0) : (1 - P) u ≠ u := by
  rwa [sub_apply, one_apply_eq_self, ne_eq, sub_eq_self]

/-- The slide of the complement of a plane not orthogonal to `u`, as a slide of the plane: at
time one it is the plane, at time zero it contains `u`. -/
def liftPlane (u : E) :
    C({P : RealGrassmannian d E // P.1 u ≠ 0} × ℝ, RealGrassmannian d E) where
  toFun p := ⟨1 - slideProj (1 - p.1.1.1) u p.2,
    (isStarProjection_slideProj p.1.1.2.1.one_sub (one_sub_apply_ne p.1.2) p.2).one_sub, by
      have h := isStarProjection_slideProj p.1.1.2.1.one_sub (one_sub_apply_ne p.1.2) p.2
      have h₁ := StarProjection.finrank_range_one_sub h
      have h₂ := StarProjection.finrank_range_one_sub p.1.1.2.1
      have h₃ := finrank_range_slideProj p.1.1.2.1.one_sub (one_sub_apply_ne p.1.2) p.2
      have h₄ := p.1.1.2.2
      omega⟩
  continuous_toFun :=
    (continuous_const.sub (continuous_slideProj
      (continuous_const.sub
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)))
      (fun p => p.1.1.2.1.one_sub) (fun p => one_sub_apply_ne p.1.2)
      continuous_snd)).subtype_mk _

/-- At time one the lift is the plane. -/
@[simp]
theorem liftPlane_one (u : E) (P : {P : RealGrassmannian d E // P.1 u ≠ 0}) :
    liftPlane u (P, 1) = P.1 :=
  Subtype.ext (by simp [liftPlane, slideProj_one])

/-- The height along a lift. -/
theorem height_liftPlane (hn : ‖u‖ = 1) (P : {P : RealGrassmannian d E // P.1 u ≠ 0}) (t : ℝ) :
    height u (liftPlane u (P, t)) = 1 - t ^ 2 * height u P.1 * (1 - height u P.1) /
      (height u P.1 + (1 - t) ^ 2 * (1 - height u P.1)) := by
  have h := inner_slideProj_apply_self P.1.2.1.one_sub hn (one_sub_apply_ne P.2) t
  change inner ℝ ((1 - slideProj (1 - P.1.1) u t) u) u = _
  rw [sub_apply, one_apply_eq_self, inner_sub_left, h, sub_apply, one_apply_eq_self,
    inner_sub_left, real_inner_self_eq_norm_sq, hn]
  simp only [height, ContinuousMap.coe_mk]
  ring

/-- The time at which the slide of a plane of height `a` has height one half. -/
def halfTime (a : ℝ) : ℝ := (a + Real.sqrt (a * (1 - a)))⁻¹

/-- At one half nothing has to move. -/
theorem halfTime_half : halfTime (1 / 2) = 1 := by
  rw [halfTime, show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- The time is continuous off height zero. -/
theorem continuousOn_halfTime : ContinuousOn halfTime (Set.Ioc 0 1) :=
  ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop)) fun a ha =>
    (add_pos_of_pos_of_nonneg ha.1 (Real.sqrt_nonneg _)).ne'

/-- Above one half the time is in the unit interval. -/
theorem halfTime_mem {a : ℝ} (ha : a ∈ Set.Icc (1 / 2 : ℝ) 1) :
    halfTime a ∈ Set.Ioc (0 : ℝ) 1 := by
  have h0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have hs := Real.sqrt_nonneg (a * (1 - a))
  refine ⟨inv_pos.2 (by linarith), inv_le_one_of_one_le₀ ?_⟩
  have h : (1 - a) ≤ Real.sqrt (a * (1 - a)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [ha.1, ha.2])
  linarith

/-- At this time the height is one half. -/
theorem slide_height_halfTime {a : ℝ} (ha : a ∈ Set.Ico (1 / 2 : ℝ) 1) :
    halfTime a ^ 2 * a * (1 - a) / (1 - a + (1 - halfTime a) ^ 2 * a) = 1 / 2 := by
  have h0 : 0 < a := lt_of_lt_of_le (by norm_num) ha.1
  have h1 : 0 < 1 - a := by linarith [ha.2]
  have hs := Real.sq_sqrt (mul_nonneg h0.le h1.le)
  have hs0 := Real.sqrt_nonneg (a * (1 - a))
  rw [halfTime]
  set r := Real.sqrt (a * (1 - a))
  have hd : a + r ≠ 0 := by linarith
  rw [div_eq_iff (by positivity)]
  field_simp
  linear_combination (-(1 : ℝ)) * hs

/-- Slides do not raise the height. -/
theorem slide_height_le {a t : ℝ} (ha : a ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    t ^ 2 * a * (1 - a) / (1 - a + (1 - t) ^ 2 * a) ≤ a := by
  have h1 : 0 < 1 - a := by linarith [ha.2]
  rw [div_le_iff₀ (add_pos_of_pos_of_nonneg h1 (mul_nonneg (sq_nonneg _) ha.1))]
  have : t ^ 2 * (1 - a) ≤ 1 - a + (1 - t) ^ 2 * a := by
    nlinarith [mul_le_mul_of_nonneg_right (show t ^ 2 ≤ 1 by nlinarith [ht.1, ht.2]) h1.le,
      mul_nonneg (sq_nonneg (1 - t)) ha.1]
  nlinarith [mul_le_mul_of_nonneg_left this ha.1]

end TangleGeneral.PlaneSides
