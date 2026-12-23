/-
The twist of a framed curve in Euclidean 3-space.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The twist of a framed curve

A normal vector field along a curve in `ℝ³` turns about the curve. The number of its turns along a
closed curve is the difference between the linking number of the curve with its push-off and the
self-linking integral of the curve.

* `Published3.twistRate γ ν t`: the rate at which the field `ν` turns about the curve `γ`.
* `Published3.totalTwist γ ν a b`: the number of turns between the parameters `a` and `b`.
-/

noncomputable section

namespace Published3

/-- The **rate of twist** at the parameter `t` of a vector field `ν` along a curve `γ` in `ℝ³`:
`|γ'| (γ', ν, ν') / |γ' × ν|²`, with the mixed product `(γ', ν, ν')`. It is used for a regular curve
and a field that is normal to it and vanishes nowhere. If `ν` has length one and `T` is the unit
tangent vector of the curve, this is the inner product of `ν'` with `T × ν`.

See more: altschuler-freidel-vassiliev-knot-invariants p.12
Convention: 0 where the curve or field has no derivative, the curve has velocity 0, or the field is parallel to it. The factor before the source's fraction is read as the length of the tangent vector; turning from a normal v towards T × v is positive: a right-handed helix's principal normal has positive twist. -/
def twistRate (γ ν : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ‖deriv γ t‖ * Matrix.det (Matrix.of ![⇑(deriv γ t), ⇑(ν t), ⇑(deriv ν t)]) /
    ‖WithLp.toLp 2 (crossProduct ⇑(deriv γ t) ⇑(ν t))‖ ^ 2

/-- The **total twist** of a normal vector field `ν` along the part of the curve `γ` between the
parameters `a` and `b`, counted in turns: the integral of the rate of twist divided by `2π`. For a
closed curve of period `p` the total twist is the one between `0` and `p`; the source calls it the
total torsion.

See more: altschuler-freidel-vassiliev-knot-invariants p.12
Convention: the value is 0 when the rate of twist is not integrable; a closed curve is given by its period, and the source has the integral over the whole curve. -/
def totalTwist (γ ν : ℝ → EuclideanSpace ℝ (Fin 3)) (a b : ℝ) : ℝ :=
  (∫ t in a..b, twistRate γ ν t) / (2 * Real.pi)

end Published3

end
