/-
The scalar curvature of a Riemannian metric.
-/
import Canon.Riemannian.Ricci

/-!
# Scalar curvature

* `Published5.RicciSurgery.RiemannianMetric n M`: the smooth Riemannian metrics on an `n`-manifold.
* `Published5.RicciSurgery.scalarCurvature g x`: the scalar curvature of the metric `g` at `x`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published5.RicciSurgery

/-- The smooth Riemannian metrics on the manifold `M` of dimension `n`. -/
abbrev RiemannianMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] : Type _ :=
  ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)

/-- The scalar curvature of the Riemannian metric `g` at the point `x`: the trace of the Ricci tensor
with respect to `g`, that is the sum of the `g^{ij} Ric(b_i, b_j)` for a basis `b` of the tangent
space, where `g^{ij}` is the inverse of the matrix `g(b_i, b_j)`.

See more: standard textbooks
Convention: the scalar curvature is the full trace, so the unit sphere of dimension n has n(n − 1). -/
noncomputable def scalarCurvature {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (x : M) : ℝ :=
  let b : Fin n → TangentSpace (𝓡 n) x := fun i => EuclideanSpace.single i (1 : ℝ)
  ∑ i, ∑ j, (Matrix.of fun i j => g.inner x (b i) (b j))⁻¹ i j *
    Riemannian.ricciTensor g x (b i) (b j)

end Published5.RicciSurgery
