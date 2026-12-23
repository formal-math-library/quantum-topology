/-
Geodesic laminations of a Riemannian manifold.
-/
import Canon.Topology.Lamination.Basic
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Geodesic laminations

A lamination of a manifold `M` (`Lamination`) is a closed subset of `M` with charts in which it is
a product `ℝᵖ × B`; its leaves are obtained by joining the slices `ℝᵖ × {y}` of the charts. When
`M` has a Riemannian metric, the lamination is geodesic if each leaf is a geodesic.

## Main definitions

* `Riemannian.IsGeodesic g S`: the subset `S` of the Riemannian manifold `(M, g)` is a geodesic,
  the image of an open interval under a curve of unit speed that locally preserves the Riemannian
  distance.
* `Lamination.IsGeodesic g L`: the lamination `L` of `(M, g)` is a geodesic lamination.

The Riemannian metric is a smooth Riemannian metric of Mathlib on the tangent bundle, a
`Bundle.ContMDiffRiemannianMetric`, and the Riemannian distance is `Manifold.riemannianEDist` for
its norms: the infimum of the lengths of the `C¹` paths between two points.
-/

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

namespace Riemannian

/-- The subset `S` of the manifold `M` is a geodesic of the Riemannian metric `g`: there are a
curve `γ : ℝ → M` and a nonempty open interval `J` with `γ '' J = S` such that every `t ∈ J` has a
neighbourhood on which `γ` preserves distances, `d (γ s) (γ s') = |s - s'|`, where `d` is the
Riemannian distance of `g`. So `γ` is a geodesic parametrised by arc length on `J`, and `S` is
the set of its points. -/
def IsGeodesic
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (S : Set M) : Prop :=
  letI : RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ∃ (γ : ℝ → M) (J : Set ℝ), IsOpen J ∧ J.OrdConnected ∧ J.Nonempty ∧ γ '' J = S ∧
    ∀ t ∈ J, ∃ ε : ℝ, 0 < ε ∧ ∀ s s' : ℝ, |s - t| < ε → |s' - t| < ε →
      Manifold.riemannianEDist 𝓘(ℝ, E) (γ s) (γ s') = ENNReal.ofReal |s - s'|

end Riemannian

namespace Lamination

/-- The lamination `L` of the manifold `M` is a **geodesic lamination** for the Riemannian metric
`g` of `M`: each of its leaves is a geodesic. A lamination is a closed subset of `M`, its support,
with charts in which the support is a product `ℝᵖ × B` and whose changes of coordinates preserve
the slices `ℝᵖ × {y}`; its leaves are the subsets of the support obtained by joining these slices.
The intended case is a hyperbolic surface, with leaves of dimension one.

See more: thurston-gt3m-notes p.200
See more: thurston-gt3m-notes p.201
Convention: a leaf is a geodesic when it is the image of a nonempty open interval under a curve that near each parameter preserves the Riemannian distance of g, the infimum of the lengths of C¹ paths; the curve need not be injective or defined for all time, and a point is not a geodesic. -/
def IsGeodesic {p k : ℕ}
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x))
    (L : Lamination M p k) : Prop :=
  ∀ ℓ ∈ L.leaves, Riemannian.IsGeodesic g ℓ

end Lamination
