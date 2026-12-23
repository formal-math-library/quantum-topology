import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.BangleBasis
import Canon.Other.Proofs.Lemmas.Skein.LaminationTriangular
import Canon.Other.Proofs.Lemmas.Skein.Positivity.BraceletsPositive
import Canon.Other.Proofs.Lemmas.Skein.Positivity.Naturality
import Canon.Other.Proofs.Algebra.PositiveBasis
import Canon.Other.Proofs.Skein.Marked.Lamination
import Canon.Other.Proofs.Skein.Marked.QPositiveBasis
import Canon.Other.Proofs.Skein.Marked.QuantumAlgebra
import Canon.Other.Proofs.Manifold.Surface.MappingClassGroup

/-!
# Bases of skein algebras of marked surfaces: proofs

The bangles, the bands and the bracelets form bases of the classical skein algebra; the bracelets
form a positive one, on which the mapping class group acts by permutations.
-/

namespace Canon.MarkedSurface

/-- The bangles, the bands and the bracelets are three bases of the classical skein algebra of a
marked surface without once punctured sphere components.

Route: Proposition 3.8 of the source, that irreducible diagrams form a basis, is
`exists_basis_bangle`: crossings resolve (`IntegerLamination.span_range_bangle`) and the state sum
is a linear map on the algebra (`exists_linearMap_mk_eq_value`); departure: its invariance is
proved by moves in boxes and sweeps of discs (`CrossingCalculus`, `exists_isotopic_monogon_off`)
in place of Reidemeister moves. Triangularity of the other two families is
`IntegerLamination.exists_basis_band_bracelet`. -/
theorem bangles_bands_bracelets_bases_proved (S : MarkedSurface)
    (hS : ¬S.HasOncePuncturedSphereComponent) :
    (∃ b : Module.Basis (Quot (IntegerLamination.IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S),
      ∀ μ, b (Quot.mk _ μ) = μ.bangle) ∧
    (∃ b : Module.Basis (Quot (IntegerLamination.IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S),
      ∀ μ, b (Quot.mk _ μ) = μ.band) ∧
    ∃ b : Module.Basis (Quot (IntegerLamination.IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S),
      ∀ μ, b (Quot.mk _ μ) = μ.bracelet := by
  obtain ⟨b, hb⟩ := exists_basis_bangle hS
  exact ⟨⟨b, hb⟩, IntegerLamination.exists_basis_band_bracelet b hb⟩

/-- The bracelets form a positive basis, and the mapping class group acts on the algebra by
automorphisms which preserve them.

Route: as in the source a product of two bracelets is one diagram, and a diagram without null
chains is resolved at a chosen crossing into such diagrams with fewer crossings
(`IntegerLamination.bracelet_mul_bracelet_mem_closure`, `CurveDiagram.exists_crossing_good`,
`CurveDiagram.exists_good_resolution`). Departures from its sections 2 and 5: null chains and
singular bigons are recognised, and crossings chosen, by values in the fundamental group of the
surface, in place of the theorem of Hass and Scott and of curve shortening; in place of
Reidemeister moves, the class with the parity of the null chains as a sign does not change under
deformations (`CurveDiagram.Deforms.signedClass_eq`). When every crossing is cyclic the loops are
powers of disjoint simple loops (`CurveDiagram.HasNoNullSegment.exists_roots`), and their
Chebyshev polynomials multiply positively
(`CurveDiagram.IsCrossingless.prod_chebyshev_mem_closure`). Naturality is
`exists_mappingClassGroup_action`. -/
theorem bracelets_positive_natural_proved (S : MarkedSurface)
    (hS : ¬S.HasOncePuncturedSphereComponent) :
    (∃ b : Module.Basis (Quot (IntegerLamination.IsIsotopic (S := S))) ℤ (ClassicalSkeinAlgebra S),
      (∀ μ, b (Quot.mk _ μ) = μ.bracelet) ∧ IsPositiveBasis b) ∧
    ∃ ρ : MappingClassGroup S.orientation (S.marked : Set S.carrier) →*
        (ClassicalSkeinAlgebra S ≃ₐ[ℤ] ClassicalSkeinAlgebra S),
      (∀ (f : markedDiffeomorphismGroup S.orientation (S.marked : Set S.carrier))
        (D D' : CurveDiagram S), D'.image = (f : S.carrier ≃ₜ S.carrier) '' D.image →
        ρ (MappingClassGroup.mk _ _ f) (ClassicalSkeinAlgebra.mk D) = ClassicalSkeinAlgebra.mk D') ∧
      ∀ g, ρ g '' Set.range (IntegerLamination.bracelet (S := S)) =
        Set.range (IntegerLamination.bracelet (S := S)) := by
  obtain ⟨-, -, b, hb⟩ := bangles_bands_bracelets_bases_proved S hS
  exact ⟨⟨b, hb, isPositiveBasis_bracelet b hb⟩, exists_mappingClassGroup_action S⟩

end Canon.MarkedSurface
