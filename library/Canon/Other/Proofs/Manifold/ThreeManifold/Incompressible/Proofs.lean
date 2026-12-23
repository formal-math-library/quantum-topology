import Canon.Other.Proofs.Lemmas.Manifold.Compressing.Criterion
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Manifold.ThreeManifold.Incompressible

/-!
# Proof of the criterion for loop incompressibility

A two-sided surface that is not π₁-injective has a compressing disc by the loop theorem, and a
null-homotopic simple closed curve of a surface bounds a disc in it.
-/

noncomputable section

open Metric

namespace Canon

/-- Loop incompressibility of two-sided surfaces is π₁-injectivity.

Route: the loop theorem on one side of the surface
(`IsProperlyEmbeddedSurface.exists_isCompressingDisc_of_not_isPi1Injective`, through
`exists_smooth_levelDisc_of_map`); a null-homotopic simple closed curve of a surface bounds a disc
(`boundsDiscIn_univ_of_injOn_sphere`). Departures: the manifold is topological, so a smooth
structure near the singular disc comes from handle straightening
(`Smoothing.exists_smoothNeighbourhood`), and no triangulation is used. -/
theorem isLoopIncompressible_iff_isPi1Injective_proved {M : Type*} [TopologicalSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) {S : Set M} (hS : IsProperlyEmbeddedSurface S)
    (hS₂ : IsTwoSided S)
    (hsphere : ∀ x ∈ S,
      IsEmpty (connectedComponentIn S x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hplane : ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ RealProjectivePlane))
    (hdisc : ∀ x ∈ S,
      Nonempty (connectedComponentIn S x ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) →
        ¬ IsBoundaryParallel (connectedComponentIn S x)) :
    IsLoopIncompressible S ↔ IsPi1Injective S :=
  isLoopIncompressible_iff_isPi1Injective_of_handleStraightens Smoothing.handleStraightens hM hS
    hS₂ hsphere hplane hdisc

end Canon
