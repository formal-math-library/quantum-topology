/-
The norm of the Ricci tensor of a Riemannian manifold.
-/
import Canon.Published3.Riemannian.TensorInner
import Canon.Published3.Riemannian.TwoTensor

/-!
# The norm of the Ricci tensor

* `Published3.Riemannian.ricciNormSqAt g x`: the squared norm `|Ric|²` of the Ricci tensor of a
  Riemannian manifold at the point `x`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The **squared norm of the Ricci tensor** `|Ric|²` of the Riemannian metric `g` on the
`n`-manifold `M` at the point `x`: the number `∑ g^{ik} g^{jl} R_{ij} R_{kl}`, computed in the
preferred chart at `x`. It is the sum of the squares of the components of the Ricci tensor in an
orthonormal basis of the tangent space.

See more: standard notion (norm of the Ricci tensor)
Convention: all pairs of indices count, so the unit sphere has |Ric|² = n (n − 1)². -/
noncomputable def ricciNormSqAt
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (x : M) : ℝ :=
  tensorNormSq (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
    (ricciComponents (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x)))
    (chartAt (EuclideanSpace ℝ (Fin n)) x x)

end Published3.Riemannian
