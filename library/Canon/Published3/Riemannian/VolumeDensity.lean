/-
The density of the Riemannian volume in coordinates.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The volume density of a metric in coordinates

In coordinates `y = (y_1, …, y_n)` the Riemannian volume is `√(det g_ij(y)) dy_1 ⋯ dy_n`.

* `Published3.Riemannian.volumeDensity g y`: the factor `√(det g_ij(y))`.
-/

namespace Published3.Riemannian

/-- The density at `y` of the volume of a Riemannian metric `g` written in coordinates on `ℝⁿ`:
the square root `√(det g_ij(y))` of the determinant of the matrix of `g_y` in the standard basis.
The volume of a region `R` of the coordinate domain is the integral of the density over `R`.

See more: purcell-hyperbolic-knot-theory p.43
Convention: the metric is a function g on ℝⁿ with values in the bilinear forms, positive definite where it is a metric; the density is taken with respect to Lebesgue measure and has no sign of an orientation; where the determinant is negative, so that g is no metric, the value is 0. -/
noncomputable def volumeDensity {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(Matrix.det (Matrix.of fun i j : Fin n =>
    g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)))

end Published3.Riemannian
