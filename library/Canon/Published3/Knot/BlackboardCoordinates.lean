/-
Coordinates near a curve in space with the blackboard framing as an axis.
-/
import Canon.Published3.Knot.BlackboardField
import Mathlib.Analysis.Complex.Basic

/-!
# The normal coordinates of the blackboard framing

A framing of a curve in space, together with a second normal direction, gives coordinates near the
curve: one coordinate runs along the curve, and the two others measure the way from the curve along
the two directions.  For the blackboard framing the second direction is the vertical one.

## Main definitions

* `Published3.blackboardCoordinates γ`: the normal coordinates of the blackboard framing along the
  curve `γ`.
-/

namespace Published3

/-- The normal coordinates of the blackboard framing along the curve `γ` in `ℝ³`.  The point with
the coordinates `(t, a + b i)` is `γ t + a n(t) + b e₃`, where `n(t)` is the vector of the
blackboard framing at `γ t`, which is parallel to the plane of projection, and `e₃` is the upward
vertical unit vector.

The line `t ↦ (t, 0)` gives the curve itself, and `t ↦ (t, a)` its push-off by `a` along the
blackboard framing.  When the projection of `γ` is an immersed curve these are local coordinates of
space near the curve.

See more: standard notion (normal coordinates of a framed curve)
Convention: the plane of projection is the plane of the first two coordinates; the two normal coordinates form a complex number, as for `Knot.Tube`; the real axis points to the left of the drawn curve and the imaginary axis upwards. -/
noncomputable def blackboardCoordinates (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  γ p.1 + p.2.re • blackboardField γ p.1 + p.2.im • EuclideanSpace.single 2 1

end Published3
