/-
The Kähler potential of the Fubini–Study metric of the Riemann sphere.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The Kähler potential of the round metric

## Main definition

* `Published3.fubiniStudyPotential z`: the function `log (1 + |z|²)` on the complex plane.
-/

namespace Published3

/-- The **Kähler potential of the Fubini–Study metric** of the Riemann sphere in the coordinate `z`
of the plane `ℂ`: the function `log (1 + |z|²)`.  Its derivative `∂² / ∂z ∂z̄` is the factor
`1 / (1 + |z|²)²` of the metric.

See more: standard textbooks
Convention: the potential that vanishes at the origin; the metric is that of a sphere of radius `1 / 2`, and a multiple of the metric has the same multiple of this function as potential. -/
noncomputable def fubiniStudyPotential (z : ℂ) : ℝ :=
  Real.log (1 + ‖z‖ ^ 2)

end Published3
