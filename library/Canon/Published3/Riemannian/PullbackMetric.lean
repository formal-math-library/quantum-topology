/-
The pull-back of a Riemannian metric.
-/
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Pull-back of a Riemannian metric

* `Published3.Riemannian.pullbackMetric g φ`: the pull-back `φ^*g` of a Riemannian metric `g` by a
  map `φ` between manifolds. For a parametrisation of an open subset it is a metric in coordinates,
  as `Riemannian.christoffel` and `Riemannian.ricci` take it.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {M N : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- The **pull-back** `φ^*g` of the Riemannian metric `g` on the manifold `M` by the map `φ` from
the manifold `N` to `M`: at the point `y` it is the bilinear form
`(u, v) ↦ g(dφ_y(u), dφ_y(v))` on the tangent space of `N`, which is the model space `F`.

See more: standard textbooks
Convention: only the values of the map near y matter; where it is not differentiable the form is 0; it is an inner product exactly where the derivative is injective. -/
noncomputable def pullbackMetric
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (φ : N → M) (y : N) : F →L[ℝ] F →L[ℝ] ℝ :=
  let A : F →L[ℝ] E := mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) φ y
  let B : E →L[ℝ] E →L[ℝ] ℝ := g.inner (φ y)
  B.bilinearComp A A

end Published3.Riemannian
