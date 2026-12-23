import Canon.Topology.Knot.FiniteType.KnotAlgebra
import Mathlib.Analysis.Calculus.Deriv.Shift

open Real

namespace KnotAlgebraWideningFactorsThrough

/-- The parametrized knot `f` started at `e^{ia}` instead of `1`: `z ↦ f(e^{ia} z)`. -/
noncomputable def rotate (f : ParametrizedKnot) (a : ℝ) : ParametrizedKnot where
  toFun z := f (Circle.exp a * z)
  injective' z w h := mul_left_cancel (f.injective' h)
  contDiff' := by
    have h : (fun t => f (Circle.exp a * Circle.exp t)) = fun t => f (Circle.exp (a + t)) :=
      funext fun t => by rw [Circle.exp_add]
    rw [h]
    exact f.contDiff'.comp (contDiff_const.add contDiff_id)
  deriv_ne_zero' t := by
    have h : (fun t => f (Circle.exp a * Circle.exp t)) = fun t => f (Circle.exp (a + t)) :=
      funext fun t => by rw [Circle.exp_add]
    rw [h, deriv_comp_const_add (f := fun t => f (Circle.exp t))]
    exact f.deriv_ne_zero' (a + t)

/-- `f` started at `e^{ia}` is a reparametrization of `f` by a rotation of the circle (degree
`1`), so it has the knot type of `f`. -/
theorem knotType_rotate (f : ParametrizedKnot) (a : ℝ) :
    KnotType.mk (rotate f a) = KnotType.mk f := by
  have hR : ParametrizedKnot.Reparam 1 f (rotate f a) := by
    refine ⟨fun z => Circle.exp a * z, ⟨fun t => a + t, contDiff_const.add contDiff_id,
      fun t => ?_, fun t => ?_, fun t => ?_⟩, rfl⟩
    · rw [deriv_const_add, deriv_id'']
      norm_num
    · push_cast
      ring
    · rw [Circle.exp_add]
  unfold KnotType.mk
  exact congrArg (Quot.mk _) (Quot.sound hR).symm

/-- Domination between functions on parametrized knots that are not knot invariants: the
basepoint `I₁ f = f(1)` dominates its first coordinate `I₂ f = f(1)₀`; and the plane circle and
the plane circle started at `-1` have one knot type, but `I₂` reads `1` on the one and `-1` on
the other, so `I₂` (and so `I₁`) is no knot invariant. The source's standing assumption (the
functions are knot invariants) fails at this instance. -/
theorem factorsThrough_basepoint_not_invariant :
    Function.FactorsThrough (fun f : ParametrizedKnot => f 1 0) (fun f : ParametrizedKnot => f 1) ∧
      KnotType.mk (rotate ParametrizedKnot.standardCircle π) =
        KnotType.mk ParametrizedKnot.standardCircle ∧
      ParametrizedKnot.standardCircle 1 0 = 1 ∧
      rotate ParametrizedKnot.standardCircle π 1 0 = -1 := by
  refine ⟨fun f g h => by simp only [h], knotType_rotate _ _, ?_, ?_⟩
  · change ((1 : Circle) : ℂ).re = 1
    simp
  · change ((Circle.exp π * 1 : Circle) : ℂ).re = -1
    rw [mul_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi]

end KnotAlgebraWideningFactorsThrough
