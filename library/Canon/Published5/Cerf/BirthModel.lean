/-
The birth of two critical points of the indices one and two in four-space.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The model of a birth

A one-parameter family of functions on four-space in which two critical points appear, of the
indices one and two.

## Main definitions

* `Published5.Cerf.birthModel`: the family.
-/

namespace Published5.Cerf

/-- The functions `x₀³ + σ x₀ - x₁² + x₂² + x₃²` on four-space.  For `σ > 0` there is no critical
point; for `σ < 0` there are two, one of index one with a negative value and one of index two with
a positive value. -/
def birthModel (σ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  x 0 ^ 3 + σ * x 0 - x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2

end Published5.Cerf
