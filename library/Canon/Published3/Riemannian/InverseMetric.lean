/-
The inverse of a Riemannian metric written in coordinates.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The inverse metric in local coordinates

A Riemannian metric on an open subset of `ℝⁿ` is, in coordinates, a function `g` from `ℝⁿ` to
bilinear forms, with the components `g_ij = g(e_i, e_j)`.

* `Published3.Riemannian.inverseMetric g y`: the matrix `g^ij` inverse to `g_ij` at the point `y`,
  with which the indices of tensors are raised and contracted.
-/

namespace Published3.Riemannian

/-- The **inverse metric** `g^ij` at the point `y`, for a metric `g` written in coordinates on
`ℝⁿ`: the inverse of the matrix of the components `g_ij = g(e_i, e_j)`, so that
`∑ⱼ g^ij g_jk` is `1` for `i = k` and `0` otherwise.

See more: standard notion (inverse of the metric tensor)
Convention: the metric is given in coordinates, as a function from ℝⁿ to bilinear forms; at a point where it is degenerate the matrix is 0. -/
noncomputable def inverseMetric {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.of fun i j => g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))⁻¹

end Published3.Riemannian
