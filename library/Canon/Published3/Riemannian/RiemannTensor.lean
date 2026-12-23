/-
The Riemann curvature tensor with all indices lowered.
-/
import Canon.Published3.Riemannian.TensorComponents
import Canon.Riemannian.Curvature

/-!
# The covariant Riemann curvature tensor

A Riemannian metric on an open subset of `ℝⁿ` is, in coordinates, a function `g` from `ℝⁿ` to
bilinear forms, with the curvature tensor `R(u, v) w`.

* `Published3.Riemannian.riemannTensor g`: the covariant four-tensor
  `R_ijkl = g(R(∂_i, ∂_j) ∂_k, ∂_l)`.
-/

namespace Published3.Riemannian

/-- The **Riemann curvature tensor** of the metric `g` as a covariant four-tensor, in coordinates:
`R_ijkl = g(R(∂_i, ∂_j) ∂_k, ∂_l) = ∑ₘ R_ijk^m g_ml`. The last index of `R_ijk^l` is lowered with
the metric.

See more: standard textbooks
Convention: R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_W Z, W the bracket of X and Y, and the lowered index is the last one, so R_ijji is positive on round spheres; the metric is a function from ℝⁿ to bilinear forms, and derivatives are fderiv, so 0 where they do not exist. -/
noncomputable def riemannTensor {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : CovariantTensor n 4 :=
  fun I y => g y
    (_root_.Riemannian.curvature g y (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)
      (EuclideanSpace.single (I 2) 1)) (EuclideanSpace.single (I 3) 1)

end Published3.Riemannian
