/-
Artin's spinning of a curve in a half-space.
-/
import Canon.SurfaceKnot.TwistSpin

/-!
# Spinning

In `ℝ⁴` the half-space `z ≥ 0` of `ℝ³` can be turned about its boundary plane, and one full turn
sweeps out the whole of `ℝ⁴`. A curve in the half-space sweeps out a surface. If the curve is a
knotted arc with its two ends in the boundary plane, the surface is a sphere, which is knotted like
the arc.

## Main definitions

* `Published3.spin γ`: the surface that the curve `γ` sweeps out, parametrized by the angle of the
  turn and the parameter of the curve.
-/

namespace Published3

/-- The surface obtained by *spinning* the curve `γ` in the half-space `z ≥ 0` of `ℝ³` about the
boundary plane `z = 0` (Artin's construction). When the half-space is turned by the angle `φ` about
this plane, the point `γ t = (x, y, z)` comes to `(x, y, z cos φ, z sin φ)`, and this is the value
at `(φ, t)`.

Original citation: Artin, Zur Isotopie zweidimensionaler Flächen im R₄.
See more: Friedman, Knot spinning, arXiv:math/0410606, Section 3.1; Meier, Zupan, Bridge trisections of
knotted surfaces in S^4, arXiv:1507.08370, Section 5.1 (after Artin, 1925)
Convention: the half-space turns about the plane of its first two coordinates, from the third coordinate axis of `ℝ⁴` to the fourth; `φ` is any real number, and one full turn gives the usual spun surface. -/
noncomputable def spin (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 4) :=
  SurfaceKnot.spinPoint q.1 (γ q.2)

end Published3
