import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The angle of two crossing geodesics of the hyperbolic plane

A geodesic of the upper half-plane with real end points is a half-circle.  Two of them cross when
their end points separate each other, and the cross-ratio of the four end points gives the angle.

## Main definitions

* `Published2.Hyperbolic.crossingAngle x y x' y'`: the angle of the geodesics `xy` and `x'y'`.
-/

namespace Published2.Hyperbolic

/-- The **angle of two crossing geodesics** of the upper half-plane, with the real end points `x`,
`y` and `x'`, `y'`: the angle `θ` between `0` and `π`, at the point where they cross, of the
half-lines to `x` and to `x'`.  It is given by the cross-ratio
`sin² (θ / 2) = (x' - x)(y' - y) / ((y - x)(y' - x'))`.

See more: standard textbooks
Convention: the end points are real, in the order `x < x' < y < y'`; the half-lines to `y` and to `y'` have the same angle. A pair of geodesics with an end point at infinity is left out; an isometry moves it to such a pair. -/
noncomputable def crossingAngle (x y x' y' : ℝ) : ℝ :=
  2 * Real.arcsin √((x' - x) * (y' - y) / ((y - x) * (y' - x')))

end Published2.Hyperbolic
