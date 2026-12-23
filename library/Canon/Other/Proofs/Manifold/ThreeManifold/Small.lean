import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# 3-manifolds with only boundary parallel incompressible surfaces

A 3-manifold may have no incompressible surface other than the boundary parallel ones, surfaces
with boundary included. Incompressible surfaces are meant here in the sense of Culler and Shalen,
in which a sphere that bounds no ball is incompressible.
-/

namespace Canon

open Metric

/-- A 3-manifold contains no incompressible, non-boundary parallel surface: each two-sided,
compact, connected, properly embedded surface in it that is π₁-injective and is not a sphere
bounding a ball is boundary parallel. Bullock calls such manifolds small.

-/
def HasOnlyBoundaryParallelIncompressibleSurfaces (M : Type*) [TopologicalSpace M] : Prop :=
  ∀ S : Set M, IsProperlyEmbeddedSurface S → IsCompact S → IsConnected S → IsTwoSided S →
    IsPi1Injective S →
    (Nonempty (S ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → ¬ BoundsBall S) →
    IsBoundaryParallel S

end Canon
