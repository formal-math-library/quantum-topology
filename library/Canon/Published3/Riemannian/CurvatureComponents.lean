/-
The components of the Riemann curvature tensor in coordinates.
-/
import Canon.Riemannian.Curvature
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The components of the curvature tensor

In coordinates on `ℝⁿ`, with the coordinate fields `∂_1, …, ∂_n`, the curvature tensor of a
Riemannian metric has the components `R_ijk^l` with `R(∂_i, ∂_j) ∂_k = ∑_l R_ijk^l ∂_l`.

* `Published3.Riemannian.curvatureComponent g i j k l y`: the number `R_ijk^l` at `y`.
-/

namespace Published3.Riemannian

/-- The component `R_ijk^l` at `y` of the Riemann curvature tensor of a metric `g` written in
coordinates on `ℝⁿ`: the `l`-th coordinate of the vector `R(∂_i, ∂_j) ∂_k`, so that
`R(∂_i, ∂_j) ∂_k = ∑_l R_ijk^l ∂_l`.

Original citation: Lee, Introduction to Riemannian Manifolds.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definition 1.4)
Convention: the curvature tensor is R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_W Z, W the bracket of X and Y, and the upper index comes last; the metric is a function on ℝⁿ with values in the bilinear forms, and derivatives are fderiv, so 0 where the Christoffel symbols are not differentiable. -/
noncomputable def curvatureComponent {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (i j k l : Fin n) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  _root_.Riemannian.curvature g y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    (EuclideanSpace.single k 1) l

end Published3.Riemannian
