/-
The curvature operator of a Riemannian manifold at a point.
-/
import Canon.Published3.Riemannian.RiemannTensor
import Canon.Riemannian.Pinched

/-!
# The curvature operator at a point of a Riemannian manifold

At a point of a Riemannian manifold the curvature tensor with all indices lowered is a symmetric
bilinear form on bivectors, the curvature operator.

* `Published3.Riemannian.curvatureOperatorAt g x`: this form, given by its components `R_ijkl` in
  the coordinates of the preferred chart at `x`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The **curvature operator** of the Riemannian metric `g` on the `n`-manifold `M` at the point
`x`: the curvature tensor at `x` as a symmetric form on the bivectors of the tangent space, given by
its components `R_ijkl = g(R(∂_i, ∂_j) ∂_k, ∂_l)` in the basis `∂_1, …, ∂_n` of the tangent space
that belongs to the preferred chart at `x`. Another chart gives the components of the same form in
another basis.

Original citation: Hamilton, Four-manifolds with positive curvature operator.
See more: standard notion (Morgan and Tian, Ricci Flow and the Poincaré Conjecture, arXiv:math/0607607,
Definition 1.7 (after Hamilton, 1986))
Convention: the form is given by its components in the basis of the tangent space that belongs to the preferred chart at x; its value at bivectors φ and ψ is ∑ R_ijkl φ_ij ψ_lk, positive on round spheres; R(X, Y) Z = ∇_X ∇_Y Z − ∇_Y ∇_X Z − ∇_W Z, W the bracket of X and Y. -/
noncomputable def curvatureOperatorAt
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) (I : Fin 4 → Fin n) : ℝ :=
  riemannTensor (_root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
      (chartAt (EuclideanSpace ℝ (Fin n)) x)) I
    (chartAt (EuclideanSpace ℝ (Fin n)) x x)

end Published3.Riemannian
