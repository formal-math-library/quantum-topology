/-
The Laplacian of a function for a Riemannian metric written in coordinates.
-/
import Canon.Published3.Riemannian.Hessian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The Laplacian of a function

For a Riemannian metric `g` written in coordinates on `ℝⁿ` the Laplacian of a function, or
Laplace–Beltrami operator, is the trace of its Hessian by the metric.

* `Published3.Riemannian.laplacian g f y`: the Laplacian `Δf` at the point `y`.
-/

namespace Published3.Riemannian

/-- The **Laplacian** `Δf` at the point `y` of a function `f`, for the metric `g` written in
coordinates on `ℝⁿ`: the trace `∑ g^{ij} ∇_i∇_j f` of the Hessian, with `g^{ij}` the inverse of the
matrix `g_ij` of the metric. It is the Laplace–Beltrami operator of the metric.

See more: standard notion (Laplace–Beltrami operator)
Convention: the sign is that of analysis, so that on Euclidean space the Laplacian is the sum of the second partial derivatives; the metric and the function are given in coordinates; where the matrix of g is not invertible the value is 0. -/
noncomputable def laplacian {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  let e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  ∑ i, ∑ j, (Matrix.of fun i j => g y (e i) (e j))⁻¹ i j * hessian g f y (e i) (e j)

end Published3.Riemannian
