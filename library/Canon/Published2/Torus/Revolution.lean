/-
The torus of revolution in three-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The torus of revolution

A circle of radius `r`, turned about an axis in its plane at the distance `R` from its centre,
sweeps out a torus: the set of the points at distance `r` from the circle of radius `R` about the
axis.

## Main definitions

* `Published2.TorusOfRevolution.equation R r`: the function on `ℝ³` whose zeros are the points of
  this torus, the axis being that of the third coordinate.
-/

namespace Published2.TorusOfRevolution

/-- The defining function of the *torus of revolution* in `ℝ³`, made of the points at distance `r`
from the circle of radius `R` about the origin in the plane of the first two coordinates:
`(√(x₀² + x₁²) - R)² + x₂² - r²`.  The torus is the set of its zeros.

See more: standard textbooks
Convention: the axis of the torus is the third coordinate axis and its centre the origin; the function is negative inside the torus and positive outside; `R` and `r` may be any real numbers, the torus being embedded for `0 < r < R`. -/
noncomputable def equation (R r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (√(x 0 ^ 2 + x 1 ^ 2) - R) ^ 2 + x 2 ^ 2 - r ^ 2

end Published2.TorusOfRevolution
