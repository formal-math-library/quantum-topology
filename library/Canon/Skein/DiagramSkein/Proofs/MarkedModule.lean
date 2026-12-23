/-
The multicurve bases of the two skein modules of a marked surface: proof.
-/
import Canon.Lemmas.MixedLemmas.Skein.Proofs.MarkedBasis
import Canon.Skein.DiagramSkein.Proofs

/-!
# The multicurve basis theorem for framed links and for diagrams: proof

The isotopy classes of multicurves form a basis of the Kauffman bracket skein module of framed links
of a marked surface, and of its skein module of link diagrams.
-/

open scoped Manifold ContDiff
open MixedLemmas.Skein

namespace Skein

/-- The multicurve basis theorem for the skein module of framed links and for the skein module of
link diagrams.

Route: for diagrams (`multicurveClass_basis_diagramSkeinModule_proved`) spanning by resolution of
the crossings and removal of the contractible loops, as in the sketch of Przytycki and Sikora
(`LoopSkein.mk_eq_of_isKauffmanTriple`, `LoopSkein.mk_eq_pow_smul_strip`), and independence by the
Kauffman state sum (`TripleRecursion.exists_stateSum`), in place of the confluence theory of Sikora
and Westbury, which the sketch cites.  The theorem for closed curves (Przytycki; Przytycki and
Sikora), whose proofs the source extends, is not used: it is the case without marked points.
Framed links are reduced to diagrams (`MixedLemmas.Skein.exists_basis_markedSkeinModule`): the ends
over the marked points are made standard in charts and pushed along the boundary onto the middle
level; links with flat framings span, and the map to the module of diagrams sends them to unit
multiples of the classes of their core curves, so the classes of the multicurves are independent.
The ends of a multicurve that draws a link, or of any multicurve on circles, slide back along the
boundary to the ends of such a core (`FurtherNotions.MarkedLinks.exists_isotopicB_levelPoints`,
`FurtherNotions.MarkedLinks.exists_isDrawnBy`).
Departure: the source identifies the two modules by projecting links to diagrams; here only the map
from links to diagrams is used, on the spanning set. -/
theorem multicurveClass_basis_markedSkeinModule_proved
    {F : Type*} [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
    {B : Set F} (S : MarkedSurface F B) (R : Type*) [CommRing R] (A : Rˣ) :
    (letI : AddCommMonoid (MarkedSkeinModule S.orientation B R A) :=
        (Submodule.Quotient.addCommGroup _).toAddCommMonoid
     letI : Module R (MarkedSkeinModule S.orientation B R A) := Submodule.Quotient.module _
     ∃ b : Module.Basis {c : MulticurveClass B // ∃ D ∈ c, ∃ (L : Set (F × ℝ))
          (hL : IsMarkedLink (𝓡∂ 2) B L), IsDrawnBy S.orientation ⟨L, hL⟩ D} R
          (MarkedSkeinModule S.orientation B R A),
        ∀ c, ∀ D ∈ c.1, ∀ v, IsSkeinClassOf v D.carrier ↔ v = b c) ∧
      ((∀ x ∈ B, IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x)) →
        ∀ c : MulticurveClass B, ∃ D ∈ c, ∃ (L : Set (F × ℝ)) (hL : IsMarkedLink (𝓡∂ 2) B L),
          IsDrawnBy S.orientation ⟨L, hL⟩ D) ∧
      ∃ b : Module.Basis (MulticurveClass B) R (DiagramSkeinModule R A B),
        ∀ (c : MulticurveClass B) (D : SurfaceDiagram B), D ∈ c →
          b c = DiagramSkeinModule.mk R A D := by
  have e (c : MulticurveClass B) : (∃ D ∈ c, ∃ L, IsDrawnBy S.orientation L D) ↔
      ∃ D ∈ c, ∃ (L : Set (F × ℝ)) (h : IsMarkedLink (𝓡∂ 2) B L),
        IsDrawnBy S.orientation ⟨L, h⟩ D :=
    ⟨fun ⟨D, hD, L, h⟩ => ⟨D, hD, L.1, L.2, h⟩, fun ⟨D, hD, L, h, h'⟩ => ⟨D, hD, ⟨L, h⟩, h'⟩⟩
  obtain ⟨b, hb⟩ := exists_basis_markedSkeinModule S R A
  exact ⟨⟨b.reindex (Equiv.subtypeEquivRight e), fun c D hD v =>
      (hb _ D hD v).trans (by exact Eq.congr_right (b.reindex_apply _ c).symm)⟩,
    fun h c => (e c).1 (FurtherNotions.MarkedLinks.exists_isDrawnBy S h c),
    multicurveClass_basis_diagramSkeinModule_proved S R A⟩

end Skein
