import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Closed
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Disc
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.Injective
import Canon.Other.Proofs.Lemmas.Manifold.HakenTransport
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SmoothModel
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.SphereBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.ClosedExistence
import Canon.Other.Proofs.Manifold.FirstCohomology
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken
import Mathlib.Topology.Homotopy.Equiv

/-!
# Proofs of the sufficiently large criterion and of rigidity of Haken manifolds

Boundary without spheres gives first cohomology by half lives, half dies; the surface comes from a
parallel copy of the boundary, from the loop theorem, or from an action on the line. Homotopy
equivalent closed Haken manifolds are cut along dual surfaces into rigid sides.
-/

noncomputable section

open Metric Set
open scoped Manifold ContDiff

namespace Canon

/-- The criterion for being sufficiently large.

Route: the manifold is smoothed by Moise's theorem (`IsIrreducible.exists_halfSpaceModel`). Its
boundary has no sphere component, as a parallel copy of one would bound a ball
(`IsIrreducible.isEmpty_boundaryComponent_homeomorph_sphere`); so half lives, half dies
gives a non-zero class (`nontrivial_firstCohomology_of_boundary`). With empty boundary the surface
dual to a class is the reduced surface of the translation action on the line, made π₁-injective
through the loop theorem (`IsLabelledSurface.exists_lt_of_not_isPi1Injective`,
`isSufficientlyLarge_of_nontrivial_firstCohomology`). Departures: the
simplest surface is measured by the complexity of labelled surfaces; with non-empty boundary no
dual surface is used, as a parallel copy of a π₁-injective boundary
(`isSufficientlyLarge_of_isPi1Injective_boundary`) or else the disc of the loop theorem
(`isSufficientlyLarge_of_not_isPi1Injective_boundary`) is boundary incompressible at once. -/
theorem sufficientlyLarge_criterion_proved {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hor : IsOrientableManifold 3 M) (hirr : IsIrreducible M)
    (hball : IsEmpty (M ≃ₜ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    ((manifoldBoundary 3 M).Nonempty → Nontrivial (FirstCohomology M)) ∧
      ((manifoldBoundary 3 M).Nonempty ∨ Nontrivial (FirstCohomology M) →
        IsSufficientlyLarge M) := by
  obtain ⟨X, _, _, _, ⟨e⟩⟩ := hirr.exists_halfSpaceModel hor
  have := e.compactSpace
  have : ConnectedSpace X := e.surjective.connectedSpace e.continuous
  have hXor := hor.of_homeomorph e
  have hXirr := hirr.of_homeomorph e
  have := hXor.1.t2Space
  have hsphere := hXirr.isEmpty_boundaryComponent_homeomorph_sphere
    ⟨fun f => hball.false (e.trans f)⟩
  have hbd : (manifoldBoundary 3 M).Nonempty → (manifoldBoundary 3 X).Nonempty := fun h => by
    rw [← image_manifoldBoundary e]
    exact h.image e
  refine ⟨fun hb => nontrivial_firstCohomology_of_homeomorph e.symm
    (nontrivial_firstCohomology_of_boundary hXor (hbd hb) hsphere), fun h => ?_⟩
  refine (?_ : IsSufficientlyLarge X).of_homeomorph e.symm
  rcases (manifoldBoundary 3 X).eq_empty_or_nonempty with hb | hb
  · have : Nontrivial (FirstCohomology X) := nontrivial_firstCohomology_of_homeomorph e
      (h.resolve_left fun hM => (hbd hM).ne_empty hb)
    exact isSufficientlyLarge_of_nontrivial_firstCohomology hXor hXirr hb
  · by_cases hinj : IsPi1Injective (manifoldBoundary 3 X)
    · exact isSufficientlyLarge_of_isPi1Injective_boundary hXor hb hsphere hinj
    · exact isSufficientlyLarge_of_not_isPi1Injective_boundary hinj

/-- Homotopy equivalent closed Haken manifolds are homeomorphic.

Route: Waldhausen's rigidity theorem. The manifolds are smoothed
(`IsIrreducible.exists_smoothModel`, `IsHaken.exists_smoothModel`), the surface of the second is
pulled back along the isomorphism of fundamental groups to a surface dual to its tree
(`exists_surface_of_mulEquiv`, with the loop theorem in `exists_isLabelledSurface_of_action` and
π₂ = 0 by the sphere theorem, `IsIrreducible.subsingleton_piTwo`), the surfaces are matched by
`exists_homeomorph_inducing` (Dehn–Nielsen–Baer), and the cut sides are homeomorphic by peripheral
rigidity along a hierarchy (`Chartwise.isPeripherallyRigid_of_chains`), which is finite by
`Chartwise.not_forall_isStageChain_univ`, surfaces with boundary being rigid by
`PolygonScheme.exists_homeomorph_of_boundaryPathIso` and balls by
`Chartwise.IsCompactSide.isPeripherallyRigid_of_sphere_mem_edge`; they are pasted by
`CutFrame.exists_homeomorph_closed`. Departures: the homotopy equivalence is used only through
the isomorphism of fundamental groups, with no deformation of maps: a labelled surface of least
measure replaces transversality, and `TwoSidedCut.eq_or_eq_of_relIndex_ne_zero` on coverings of
the regions replaces the theorem on product regions. -/
theorem homeomorphic_of_homotopyEquiv_isHaken_proved {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsHaken M) (hN : IsHaken N)
    (hM₀ : manifoldBoundary 3 M = ∅) (hN₀ : manifoldBoundary 3 N = ∅)
    (h : Nonempty (ContinuousMap.HomotopyEquiv M N)) : Nonempty (M ≃ₜ N) := by
  have := hM.connectedSpace
  obtain ⟨f⟩ := h
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨e⟩ := f.nonempty_fundamentalGroup_mulEquiv x
  obtain ⟨g, -⟩ := exists_homeomorph_inducing_of_isHaken_closed hM hN hM₀ hN₀ e
  exact ⟨g⟩

end Canon
