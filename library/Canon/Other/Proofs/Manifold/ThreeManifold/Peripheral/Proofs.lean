import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Assembly
import Canon.Other.Proofs.Manifold.Isotopy
import Canon.Other.Proofs.Manifold.ThreeManifold.Haken
import Canon.Other.Proofs.Manifold.ThreeManifold.IBundle
import Canon.Other.Proofs.Manifold.ThreeManifold.Peripheral

/-!
# Proof of Waldhausen's theorem on isomorphisms that preserve peripheral structure

The isomorphism pairs the boundary components and peripheral rigidity of smooth models realises it;
homeomorphisms that agree on fundamental groups differ by one that is moved back along a hierarchy
to the identity.
-/

noncomputable section

namespace Canon

/-- Waldhausen's theorem on isomorphisms that preserve peripheral structure.

Route: the manifolds are replaced by smooth models, by Moise's theorem
(`IsHaken.exists_sideModel`, `IsHaken.exists_surfaceModel`), whose second homotopy vanishes by
the sphere theorem (`IsIrreducible.subsingleton_piTwo_of_manifoldBoundary_nonempty`,
`IsIrreducible.subsingleton_piTwo`) and in which Haken's finiteness of hierarchies is
`Chartwise.not_forall_isStageChain_univ`. Existence: the boundary components have different
classes of groups (`IsHaken.boundary_groups_separate`), so the theorem of Dehn, Nielsen and Baer
pairs them by homeomorphisms (`PreservesPeripheralStructure.exists_boundary_pairing`), which
peripheral rigidity along a hierarchy extends (`Chartwise.isPeripherallyRigid_of_chains`,
`exists_homeomorph_inducing_of_isHaken_closed` for empty boundary). Uniqueness: a side whose
connected edge has a group of index two is a twisted interval bundle
(`Chartwise.IsCompactSide.isIntervalBundleOverSurface`), so an inner homeomorphism is isotopic to
one that fixes the path classes of the boundary
(`Chartwise.IsCompactSide.exists_fixesPathClasses_of_inner`); a surface and its image are made
equal (`Chartwise.IsCompactSide.exists_isIsotopicToIdRel_image_eq`,
`exists_isIsotopicToIdRel_image_eq_closed`) by removing circles that bound discs, with the loop
theorem (`exists_smooth_levelDisc`), and pushing across the products between them
(`Crossing.PieceRegion.exists_isFilling`); Baer's theorem and its relative
form make the map the identity on the surface (`isIsotopicToIdRel_of_inner`,
`MarkedSurface.isIsotopicToIdRel_of_fixesPathClasses`), and the Alexander trick on balls ends the
induction (`Chartwise.isIsotopicallyRigid_of_chains`, `isIsotopicToIdRel_of_inner_closed`).
Departures: the proof is carried out on smooth models in place of piecewise linear manifolds; the
homotopy of the map to a homeomorphism, and of homotopic homeomorphisms to isotopic ones, is
replaced by the correspondences of path classes that the maps induce; parallel surfaces are found
in the universal cover through the tree of the surface rather than by the theorem on incompressible
surfaces in product bundles. -/
theorem waldhausen_peripheral_isomorphism_proved {M N : Type*} [TopologicalSpace M]
    [TopologicalSpace N] (hM : IsHaken M) (hN : IsHaken N)
    (hM₀ : IsPi1Injective (manifoldBoundary 3 M)) (hN₀ : IsPi1Injective (manifoldBoundary 3 N))
    (hI : ¬ IsIntervalBundleOverSurface M) (y : N) (x : M)
    (φ : FundamentalGroup N y ≃* FundamentalGroup M x) (hφ : PreservesPeripheralStructure φ) :
    (∃ h : N ≃ₜ M, InducesOnFundamentalGroup (h : C(N, M)) φ.toMonoidHom) ∧
      ∀ h h' : N ≃ₜ M,
        InducesOnFundamentalGroup (h : C(N, M)) (FundamentalGroup.map (h' : C(N, M)) y) →
          AreIsotopic h h' :=
  ⟨exists_homeomorph_inducing_of_isHaken hM hN hM₀ hN₀ hI φ hφ,
    areIsotopic_of_isHaken hN hN₀ hI⟩

end Canon
