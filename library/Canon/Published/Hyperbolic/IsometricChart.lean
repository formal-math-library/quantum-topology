/-
Isometric charts of Riemannian manifolds in hyperbolic space.
-/
import Canon.Geometry.SpaceForm.Model
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian

/-!
# Isometric charts in hyperbolic space

A Riemannian manifold of dimension `n` is hyperbolic when near each of its points it looks like
hyperbolic `n`-space. The charts that show this are the *isometric charts*: diffeomorphisms from
open subsets of the manifold onto open subsets of hyperbolic space that carry the metric of the
manifold to the hyperbolic metric.

Hyperbolic `n`-space is the Riemannian manifold `SpaceForm.model .neg n`, the upper sheet of the
hyperboloid with the metric that it inherits from the Lorentz form.

## Main definitions

* `Published.Hyperbolic.IsIsometricChart g φ`: the chart `φ` in hyperbolic space is isometric for
  the Riemannian metric `g`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published.Hyperbolic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The chart `φ`, a homeomorphism from an open subset of the smooth `n`-manifold `M` onto an open
subset of hyperbolic `n`-space, is an *isometric chart* for the Riemannian metric `g` on `M`: it is
an isometry from its domain onto its image, that is, a diffeomorphism whose derivative carries
the metric `g` to the hyperbolic metric.

See more: purcell-hyperbolic-knot-theory p.61 ; purcell-hyperbolic-knot-theory p.45
Convention: hyperbolic space is the upper sheet of the hyperboloid with the metric induced by the Lorentz form; the domain of the chart may be empty. -/
structure IsIsometricChart
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (φ : OpenPartialHomeomorph M (SpaceForm.model .neg n).carrier) : Prop where
  /-- The chart is smooth on its domain. -/
  contMDiffOn : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ φ.source
  /-- The inverse of the chart is smooth on the image of the chart. -/
  contMDiffOn_symm : ContMDiffOn (𝓡 n) (𝓡 n) ∞ φ.symm φ.target
  /-- At each point of the domain the hyperbolic inner product of the images of two tangent vectors
  is their inner product for `g`. -/
  metric_mfderiv : ∀ x ∈ φ.source, ∀ v w : TangentSpace (𝓡 n) x,
    (SpaceForm.model .neg n).metric (φ x) (mfderiv (𝓡 n) (𝓡 n) φ x v)
      (mfderiv (𝓡 n) (𝓡 n) φ x w) = g.inner x v w

end Published.Hyperbolic
