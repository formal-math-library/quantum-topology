import Canon.AlgebraicTopology.HomologySphere
import Canon.Manifold.OrientedHomeomorphic
import Canon.TopologicalFour.HCobordism
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Simply connected 4-manifolds up to homeomorphism: statement

The theorem of Freedman for closed smooth manifolds and that of Boyer for a boundary which is an
integral homology sphere.
-/

open scoped Manifold ContDiff

namespace TopologicalFour.HCobordism

universe u

/-- **Simply connected smooth 4-manifolds are determined up to homeomorphism by the intersection
form.**
(1) Two closed simply connected oriented smooth 4-manifolds with isometric intersection forms are
homeomorphic by an orientation-preserving homeomorphism.
(2) Let two compact simply connected oriented smooth 4-manifolds have boundaries that are
integral homology 3-spheres and isometric intersection forms. Then every orientation-preserving
homeomorphism of the boundaries extends to an orientation-preserving homeomorphism of the
manifolds.

Catalogue: qt-thm-w-step-simply-connected-four-manifolds

See more: fnop-foundations-four-manifolds p.100
See more: Boyer, Simply-connected 4-manifolds with a given boundary, Theorem 0.7 -/
theorem homeomorphic_of_isometricIntersectionForms :
    (∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]
        [TopologicalSpace N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]
        [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N] [IsManifold (𝓡 4) ∞ N]
        (o : Manifold.Orientation (𝓡 4) M) (o' : Manifold.Orientation (𝓡 4) N),
        IsometricIntersectionForms o o' 2 →
          ∃ h : M ≃ₜ N, o.HomeomorphPreserves o' h) ∧
    ∀ (M N : Type u) [TopologicalSpace M] [T2Space M] [CompactSpace M] [SimplyConnectedSpace M]
        [ChartedSpace (EuclideanHalfSpace 4) M] [IsManifold (𝓡∂ 4) ∞ M]
        [TopologicalSpace N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]
        [ChartedSpace (EuclideanHalfSpace 4) N] [IsManifold (𝓡∂ 4) ∞ N]
        (o : Manifold.Orientation (𝓡∂ 4) M) (o' : Manifold.Orientation (𝓡∂ 4) N),
        AlgebraicTopology.HasHomologyOfSphere ℤ 3 ((𝓡∂ 4).boundary M) →
        AlgebraicTopology.HasHomologyOfSphere ℤ 3 ((𝓡∂ 4).boundary N) →
        ∀ f : (𝓡∂ 4).boundary M ≃ₜ (𝓡∂ 4).boundary N,
          PreservesBoundaryOrientation o o' f → IsometricIntersectionForms o o' 2 →
            ∃ h : M ≃ₜ N, o.HomeomorphPreserves o' h ∧ ∀ x, h x.1 = (f x).1 :=
  sorry

end TopologicalFour.HCobordism
