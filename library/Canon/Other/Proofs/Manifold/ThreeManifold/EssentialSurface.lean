import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Essential surfaces

Essential surfaces in the π₁ sense: injectivity on fundamental groups stands in for the absence
of compressing discs.
-/

noncomputable section

open Set Metric Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- An essential surface in a 3-manifold, in the π₁ sense: a non-empty properly embedded surface
that is π₁-injective and boundary incompressible in the homotopy sense for embedded arcs with
ends on the boundary, has no projective plane component, no sphere component that bounds a ball,
no disc component that bounds a ball with a disc of the boundary on the same circle, and no other
component that is boundary parallel.

-/
structure IsEssentialSurface (S : Set M) : Prop where
  properlyEmbedded : IsProperlyEmbeddedSurface S
  nonempty : S.Nonempty
  isPi1Injective : IsPi1Injective S
  isBoundaryIncompressible : IsBoundaryIncompressible S
  not_projectivePlane : ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ RealProjectivePlane)
  sphere_not_boundsBall : ∀ x ∈ S,
    Nonempty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
      ¬ BoundsBall (connectedComponentIn S x)
  disc_not_boundsBall : ∀ x ∈ S,
    Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ∀ g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M,
        IsEmbedding g → range g ⊆ manifoldBoundary 3 M →
        g '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1} =
          connectedComponentIn S x ∩ manifoldBoundary 3 M →
        ¬ BoundsBall (connectedComponentIn S x ∪ range g)
  not_boundaryParallel : ∀ x ∈ S,
    IsEmpty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) →
    IsEmpty (connectedComponentIn S x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
      ¬ IsBoundaryParallel (connectedComponentIn S x)

end Canon
