/-
The norms of the covariant derivatives of the curvature tensor.
-/
import Canon.Published3.Riemannian.CovariantTensor
import Canon.Published3.Riemannian.RiemannTensor
import Canon.Published3.Riemannian.TensorInner
import Canon.Riemannian.Pinched

/-!
# The covariant derivatives of the curvature tensor

* `Published3.Riemannian.curvatureDerivNormSq g k`: the function `|∇ᵏRm|²` for a Riemannian metric
  `g` written in coordinates on `ℝⁿ`.
* `Published3.Riemannian.curvatureDerivNormSqAt g k x`: the number `|∇ᵏRm|²` at a point `x` of a
  Riemannian manifold.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

variable {n : ℕ}

/-- The **squared norm `|∇ᵏRm|²` of the `k`-th covariant derivative of the Riemann curvature
tensor** of the metric `g` written in coordinates on `ℝⁿ`. For `k = 0` it is `|Rm|²`.

See more: standard textbooks
Convention: the norm is that of `tensorNormSq`, the sum of the squares of all components in an orthonormal basis, so |Rm|² is 2 n (n − 1) on the unit sphere of dimension n. -/
noncomputable def curvatureDerivNormSq
    (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (k : ℕ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  tensorNormSq g (iteratedCovariantDerivative g (riemannTensor g) k) y

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The **squared norm `|∇ᵏRm|²` of the `k`-th covariant derivative of the curvature tensor** of a
Riemannian manifold `M` with metric `g` at the point `x`. It is computed in the preferred chart at
`x`; every chart of the atlas around `x` gives the same number.

See more: standard textbooks
Convention: the norm is that of `curvatureDerivNormSq`, with no factor for the symmetries of the tensor. -/
noncomputable def curvatureDerivNormSqAt
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (k : ℕ) (x : M) : ℝ :=
  curvatureDerivNormSq (_root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner
      (chartAt (EuclideanSpace ℝ (Fin n)) x)) k
    (chartAt (EuclideanSpace ℝ (Fin n)) x x)

end Published3.Riemannian
