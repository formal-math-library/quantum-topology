/-
Viviani's curve.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Viviani's curve

The curve in which the unit sphere meets the cylinder that has one of its radii as a diameter.

## Main definitions

* `Published3.vivianiCurve`: Viviani's curve, with a parametrisation of period `2π`.
-/

namespace Published3

/-- **Viviani's curve**: the intersection of the unit sphere with the cylinder over the circle that
has the segment from `(0, 0)` to `(1, 0)` as a diameter.  It is run through once while `t` grows by
`2π`; for `t` between `-π / 2` and `π / 2` both the latitude and the longitude of the point are `t`.

See more: standard textbooks -/
noncomputable def vivianiCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos t ^ 2, Real.cos t * Real.sin t, Real.sin t]

end Published3
