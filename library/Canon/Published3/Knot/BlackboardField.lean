/-
The vector field of the blackboard framing along a curve in space.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The field of the blackboard framing

Knots are drawn on the plane of the first two coordinates.  The blackboard framing of the drawing
is given by a field of vectors that are parallel to this plane and perpendicular to the knot.  Of
the two directions that are possible at a point this file takes the one on the left of the drawn
curve.

## Main definitions

* `Published3.blackboardField γ`: the field of the blackboard framing along the curve `γ`.
-/

namespace Published3

/-- The field of the blackboard framing along the curve `γ` in `ℝ³`. At the parameter `t` it is the
horizontal vector `(-y', x', 0)`, where `(x', y', z')` is the velocity of `γ` at `t`: the velocity
is projected to the plane of the first two coordinates and turned there by a quarter turn
anticlockwise. It vanishes exactly where the velocity is vertical or zero; a knot whose projection
is an immersed curve has no such points.

See more: cdm-vassiliev-book p.32
See more: cdm-vassiliev-book p.32
Convention: the plane of projection is the plane of the first two coordinates; of the horizontal normal directions the one on the left of the projected curve is taken, and the vectors are as long as the projected velocity. -/
noncomputable def blackboardField (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[-(deriv γ t 1), deriv γ t 0, 0]

end Published3
