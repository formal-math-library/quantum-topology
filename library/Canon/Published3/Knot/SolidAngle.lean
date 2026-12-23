/-
The solid angle subtended by a closed curve at a point of Euclidean 3-space.
-/
import Canon.Manifold.SolidAngle
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.AddCircle.Defs

/-!
# The solid angle of a closed curve

Seen from a point `x` off a closed curve in `ℝ³`, a surface spanned by the curve covers a part of
the sphere of directions.  The area of this part, counted with signs, depends on the surface only
up to multiples of the area `4π` of the sphere.  As a fraction of `4π` it is a number modulo `1`,
the solid angle subtended by the curve at `x`.

The surfaces used here are the cones over the curve.  A closed curve is given by a map `ℝ → ℝ³` of
period `2π`.

## Main definition

* `Published3.solidAngle K x`: the solid angle subtended by the closed curve `K` at the point `x`.
-/

noncomputable section

namespace Published3

/-- The solid angle under which the cone over the closed curve `K` with apex `p` is seen from the
point `x`, as a fraction of the full solid angle `4π`: the integral over the cone
`(r, t) ↦ p + r (K t - p)`, `0 ≤ r ≤ 1`, `0 ≤ t ≤ 2π`, of the solid angle form around `x`. -/
def coneSolidAngle (K : ℝ → EuclideanSpace ℝ (Fin 3)) (p x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ t in (0 : ℝ)..2 * Real.pi, ∫ r in (0 : ℝ)..1,
    Manifold.solidAngleForm (p + r • (K t - p) - x) ![K t - p, r • deriv K t]

/-- The solid angle subtended by the continuously differentiable closed curve `K` in `ℝ³`, given by
a parametrization of period `2π`, at a point `x` off the curve: the solid angle under which a
surface spanned by the curve is seen from `x`, as a fraction of the full solid angle `4π` and modulo
`1`. The surface is the cone over the curve from some point `p` such that the cone does not contain
`x`.

The solid angle counts positively where the direction of sight crosses the surface in the direction
of its normal; the normal and the direction of the curve are related by the right-hand rule.

See more: standard textbooks
Convention: at points of the curve the value is `0`; for a map `K` that is not a continuously differentiable closed curve the same integral is taken, with derivative `0` where there is none; the solid angle is divided by `4π`, and its sign follows the right-hand rule. -/
def solidAngle (K : ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : UnitAddCircle :=
  open Classical in
  if h : ∃ p, ∀ t, x ∉ segment ℝ p (K t) then (coneSolidAngle K h.choose x : UnitAddCircle) else 0

end Published3
