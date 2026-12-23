import Canon.Lemmas.Links.Hyperbolic.OrbitSpace

/-!
# The hyperbolic tube

The translations of the hyperbolic plane along a line by integral distances form an infinite cyclic
group of isometries. It acts freely and properly discontinuously; the orbit space is a tube.
-/

open scoped Manifold ContDiff
open SpaceForm

noncomputable section

namespace Published.Hyperbolic.Tube

/-- The linear map of `ℝ³` that translates the hyperbolic plane by the distance `t` along the line
`x₂ = 0`: the hyperbolic rotation by `t` in the first and the last coordinate. -/
def boost (t : ℝ) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => !₂[Real.cosh t * x 0 + Real.sinh t * x 2, x 1,
        Real.sinh t * x 0 + Real.cosh t * x 2]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp <;> ring }

/-- The coordinates of the image of a vector under a translation. -/
theorem boost_apply (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boost t x = !₂[Real.cosh t * x 0 + Real.sinh t * x 2, x 1,
      Real.sinh t * x 0 + Real.cosh t * x 2] :=
  rfl

/-- The Lorentz form of `ℝ³` in coordinates. -/
theorem lorentzForm_two (x y : EuclideanSpace ℝ (Fin 3)) :
    lorentzForm 2 x y = x 0 * y 0 + x 1 * y 1 - x 2 * y 2 := by
  rw [lorentzForm_apply, Fin.sum_univ_two]
  rfl

/-- A translation preserves the Lorentz form. -/
theorem lorentzForm_boost (t : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    lorentzForm 2 (boost t x) (boost t y) = lorentzForm 2 x y := by
  have h := Real.cosh_sq t
  simp only [lorentzForm_two, boost_apply, Matrix.cons_val]
  linear_combination (x 0 * y 0 - x 2 * y 2) * h

/-- On the hyperbolic plane the sum of the first and the last coordinate is positive. -/
theorem add_pos_of_mem {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ upperSheet 2) : 0 < x 0 + x 2 := by
  have h1 := hx.1
  have h2 : 0 < x 2 := hx.2
  rw [lorentzForm_two] at h1
  nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 2), sq_nonneg (x 0 - x 2)]

/-- A translation by `t` multiplies the sum of the first and the last coordinate by `eᵗ`. -/
theorem boost_add (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    boost t x 0 + boost t x 2 = Real.exp t * (x 0 + x 2) := by
  rw [← Real.cosh_add_sinh]
  simp only [boost_apply, Matrix.cons_val]
  ring

/-- A translation maps the hyperbolic plane to itself. -/
theorem boost_mem (t : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ upperSheet 2) :
    boost t x ∈ upperSheet 2 := by
  have h1 : lorentzForm 2 (boost t x) (boost t x) = -1 := (lorentzForm_boost t x x).trans hx.1
  refine ⟨h1, ?_⟩
  change 0 < boost t x 2
  have h2 : 0 < boost t x 0 + boost t x 2 := by
    rw [boost_add]
    exact mul_pos (Real.exp_pos t) (add_pos_of_mem hx)
  rw [lorentzForm_two] at h1
  nlinarith [sq_nonneg (boost t x 1), sq_nonneg (boost t x 0)]

/-- The action of the integers on the hyperbolic plane by translations. -/
@[reducible] def action : MulAction (Multiplicative ℤ) (upperSheet 2) where
  smul k x := ⟨boost (k.toAdd : ℝ) x.1, boost_mem _ x.2⟩
  one_smul x := Subtype.ext <| by
    change boost ((0 : ℤ) : ℝ) x.1 = x.1
    ext i
    fin_cases i <;> simp [boost_apply]
  mul_smul k l x := Subtype.ext <| by
    change boost ((k.toAdd + l.toAdd : ℤ) : ℝ) x.1 = boost (k.toAdd : ℝ) (boost (l.toAdd : ℝ) x.1)
    ext i
    fin_cases i <;> simp [boost_apply, Real.cosh_add, Real.sinh_add] <;> ring

attribute [local instance] action

/-- The position of a point of the hyperbolic plane along the line of the translations. -/
def position (x : upperSheet 2) : ℝ := Real.log (x.1 0 + x.1 2)

/-- The position depends continuously on the point. -/
theorem continuous_position : Continuous position := by
  refine Continuous.log ?_ fun x => (add_pos_of_mem x.2).ne'
  fun_prop

/-- The translation by `k` adds `k` to the position. -/
theorem position_smul (k : Multiplicative ℤ) (x : upperSheet 2) :
    position (k • x) = k.toAdd + position x := by
  change Real.log (boost (k.toAdd : ℝ) x.1 0 + boost (k.toAdd : ℝ) x.1 2) = _
  rw [boost_add, Real.log_mul (Real.exp_pos _).ne' (add_pos_of_mem x.2).ne', Real.log_exp]
  rfl

/-- The translations are continuous. -/
theorem continuousConstSMul : ContinuousConstSMul (Multiplicative ℤ) (upperSheet 2) :=
  ⟨fun k => ((boost (k.toAdd : ℝ)).continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- A translation other than the identity moves every point. -/
theorem isCancelSMul : IsCancelSMul (Multiplicative ℤ) (upperSheet 2) where
  left_cancel' k x y h := by
    have := congrArg (k⁻¹ • ·) h
    simpa using this
  right_cancel' k l x h := by
    have := congrArg position h
    rw [position_smul, position_smul, add_left_inj, Int.cast_inj] at this
    exact this

/-- The action of the translations is properly discontinuous. -/
theorem properlyDiscontinuousSMul :
    ProperlyDiscontinuousSMul (Multiplicative ℤ) (upperSheet 2) where
  finite_disjoint_inter_image {K L} hK hL := by
    obtain ⟨a, ha⟩ := (hK.image continuous_position).isBounded.subset_closedBall 0
    obtain ⟨b, hb⟩ := (hL.image continuous_position).isBounded.subset_closedBall 0
    refine ((Set.finite_Icc ⌊-(a + b)⌋ ⌈a + b⌉).preimage
      (Multiplicative.toAdd.injective.injOn)).subset ?_
    rintro k ⟨_, ⟨x, hx, rfl⟩, hl⟩
    have h1 := ha (Set.mem_image_of_mem _ hx)
    have h2 := hb (Set.mem_image_of_mem _ hl)
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le] at h1 h2
    simp only [position_smul] at h2
    refine ⟨Int.floor_le_iff.2 ?_, Int.le_ceil_iff.2 ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]

end Published.Hyperbolic.Tube

end
