/-
Framings of closed curves in a real normed space.
-/
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Framings of a closed curve

A framing of a closed curve, for example of a knot in `ℝ³`, is a vector field along the curve that
points out of the tangent line of the curve everywhere.

## Main definitions

* `Published3.ClosedCurve.IsFraming γ v`: the field `v` is a framing of the closed curve `γ`.
-/

open scoped ContDiff

namespace Published3.ClosedCurve

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The field `v` is a framing of the closed curve `γ` in the real normed space `F`.

* The curve `γ` is smooth and has period `2π`.
* The vector `v t`, attached at the point `γ t` of the curve, depends smoothly on `t`, and it has
  period `2π` too, so that it comes back to itself when the curve closes up.
* At every time the velocity of the curve and the vector of the field are linearly independent.
  So the curve never stops, and the vector of the field is never zero and never tangent to it.

See more: le-murakami-universal-vk p.5
See more: cdm-vassiliev-book p.32
Convention: the second source asks for vectors perpendicular to the knot; as for `Knot.FramedLink`, a vector need only point out of the tangent line, as in the first. The curve may cross itself and lie in any real normed space, the sources' case being a knot in `ℝ³`. -/
structure IsFraming (γ v : ℝ → F) : Prop where
  /-- The curve is smooth. -/
  contDiff_curve : ContDiff ℝ ∞ γ
  /-- The curve has period `2π`. -/
  periodic_curve : Function.Periodic γ (2 * Real.pi)
  /-- The field is smooth. -/
  contDiff : ContDiff ℝ ∞ v
  /-- The field has period `2π`. -/
  periodic : Function.Periodic v (2 * Real.pi)
  /-- The velocity of the curve and the vector of the field are linearly independent. -/
  linearIndependent (t : ℝ) : LinearIndependent ℝ ![deriv γ t, v t]

end Published3.ClosedCurve
