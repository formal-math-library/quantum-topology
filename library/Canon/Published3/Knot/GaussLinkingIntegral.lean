/-
The integral of Gauss for two closed curves in Euclidean 3-space.
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The linking integral of Gauss

Two disjoint closed curves `A` and `B` in `ℝ³`, parametrised with period one, have a linking number.
The formula of Gauss gives it as a double integral, `4π` being the area of the unit sphere.

## Main definitions

* `Published3.gaussLinkingDensity A B s t`: the integrand of the formula.
* `Published3.gaussLinkingIntegral A B`: the double integral divided by `4π`.
-/

noncomputable section

namespace Published3

/-- The integrand of the linking integral of Gauss for two curves `A` and `B` in `ℝ³`: the mixed
product of the chord `A(s) - B(t)` and the tangent vectors `A'(s)` and `B'(t)`, divided by the cube
of the length of the chord.

It is used for differentiable curves at parameters with `A(s) ≠ B(t)`.  With respect to `ds dt` it
is the density of the pull-back of the area form of the unit sphere by the direction of the vector
from `A(s)` to `B(t)`.

See more: cdm-vassiliev-book p.44
Convention: the last two vectors of the mixed product in the source are read as the derivatives of the chord, so that the sign is that of `det (A(s) - B(t), A'(s), B'(t))`; for `A(s) = B(t)` the value is `0`, and a derivative that does not exist counts as `0`. -/
def gaussLinkingDensity (A B : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) : ℝ :=
  Matrix.det (Matrix.of ![⇑(A s - B t), ⇑(deriv A s), ⇑(deriv B t)]) / ‖A s - B t‖ ^ 3

/-- The linking integral of Gauss of two closed curves `A` and `B` in `ℝ³` of period one,
`(1 / 4π) ∫₀¹ ∫₀¹ det (A(s) - B(t), A'(s), B'(t)) / |A(s) - B(t)|³ dt ds`.
For disjoint smooth closed curves it is their linking number: the degree of the map that sends
`(s, t)` to the direction of the vector from `A(s)` to `B(t)`.

See more: ohtsuki-problems-invariants p.57
See more: cdm-vassiliev-book p.44
Convention: a circle of the source is `ℝ` modulo one, and `ℝ³` has its standard orientation; the circles `(cos 2πt, sin 2πt, 0)` and `(1 + cos 2πt, 0, sin 2πt)` give `-1`; the source has closed, smooth and disjoint curves; for others the formula is kept, and an integral that does not exist counts as `0`. -/
def gaussLinkingIntegral (A B : ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, gaussLinkingDensity A B s t) / (4 * Real.pi)

end Published3

end
