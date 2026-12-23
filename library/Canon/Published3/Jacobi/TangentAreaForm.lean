/-
The area form of the sphere pulled back by the tangent directions of a family of curves.
-/
import Canon.Manifold.SolidAngle
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The area swept out by the tangent directions

When a knot moves, its tangent directions move on the sphere.  The anomalous faces contribute to
the variation of a configuration space integral a multiple of the area that these directions sweep
out, the integral along the knot of the form defined here.

## Main definition

* `Published3.tangentAreaForm γ τ u`: the value at the parameters `τ` of the family and `u` of the
  curve.
-/

noncomputable section

namespace Published3

/-- The **pull-back by the tangent map** of the rotation-invariant area form of total mass one on
the sphere, for a family of curves `γ τ` in space: the map takes the time `τ` and the parameter `u`
to the direction of the derivative of the curve `γ τ` at `u`.  The value is taken on the two
coordinate vectors, that along the curve first and that along the family second.

See more: thurston-integral-expressions-vassiliev p.3
Convention: the value on `∂/∂u`, along the curve, and then `∂/∂τ`, along the family. Written with the form `Manifold.solidAngleForm` of the punctured space, so the derivative need not have length one; for curves without stationary points, and zero where the derivative vanishes. -/
def tangentAreaForm (γ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (τ u : ℝ) : ℝ :=
  Manifold.solidAngleForm (deriv (γ τ) u)
    ![deriv (deriv (γ τ)) u, deriv (fun σ => deriv (γ σ) u) τ]

end Published3

end
