/-
The parallels of a plane curve.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.TwoDim

/-!
# Parallels of a plane curve

Moving every point of a regular plane curve by the distance `s` along the normal on its left gives
another curve, the parallel at distance `s`, also called an offset curve.

## Main definition

* `Published2.PlaneCurve.parallel o γ s`: the parallel of the curve `γ` at the distance `s`.
-/

noncomputable section

namespace Published2.PlaneCurve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]

/-- The **parallel** of the curve `γ` in an oriented Euclidean plane at the signed distance `s`:
the curve `t ↦ γ(t) + s n(t)`, where the unit normal `n(t)` is the unit tangent vector
`γ'(t) / ‖γ'(t)‖` turned by a right angle to the left.

Original citation: Bruce, Giblin, Curves and Singularities.
See more: standard notion (Petrunin, Zamora Barrera, What is differential geometry: curves and surfaces,
arXiv:2012.11814, Exercise 6.7)
Convention: for `s > 0` the parallel runs on the left of `γ`; where the curve is not regular, `γ'(t) = 0` or `γ` without derivative, the point `γ(t)` stays in its place. -/
def parallel (o : Orientation ℝ E (Fin 2)) (γ : ℝ → E) (s t : ℝ) : E :=
  γ t + (s / ‖deriv γ t‖) • o.rightAngleRotation (deriv γ t)

end Published2.PlaneCurve

end
