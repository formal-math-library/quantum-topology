import Canon.Bridge.Proofs.Virtual.StableClasses
import Canon.Virtual.StableEquivalence.Statements

/-!
# Virtual links as stable classes of links in thickened surfaces: proof
-/

namespace Virtual

/-- Virtual links are the stable classes of oriented links in thickened surfaces.

Route: the source goes from virtual link diagrams to abstract link diagrams (Theorem 3.3) and from
these to diagrams on surfaces (Proposition 3.4).  Neither step is used.  Virtual links are Gauss
diagrams up to moves by definition; every Gauss diagram is realised on a surface of handles
(`Canon.GaussDiagram.exists_linkInThickenedSurface`), and links with equivalent diagrams are stably
equivalent through cellular links
(`Canon.LinkInThickenedSurface.isStablyEquivalent_of_isVirtuallyEquivalent`).  Diagrams on a surface
up to Reidemeister moves are links up to isotopy: general position gives a regular projection
(`Canon.SurfaceLink.exists_isIsotopic_isGaussDiagramOf`), and the events of a generic isotopy are
the three moves (`Canon.SurfaceLink.IsIsotopic.isVirtuallyEquivalent`).  All this is proved for
links in the form of the other part of the library, where stable equivalence is the same
(`Virtual.SurfaceLink.orientedStablyEquivalent_iff_isStablyEquivalent`). -/
theorem virtual_links_are_stable_classes_of_links_in_thickened_surfaces_proved :
    (∀ P : SurfaceLink, ∃ (P' : SurfaceLink) (G : GaussDiagramB P'.n),
      P.IsIsotopic P' ∧ P'.HasGaussDiagram G) ∧
    ∃ Φ : Quot SurfaceLink.OrientedStablyEquivalent → (Σ n : ℕ, VirtualLink n),
      (∀ (P : SurfaceLink) (G : GaussDiagramB P.n), P.HasGaussDiagram G →
          ∃ L : VirtualLink P.n, Φ (Quot.mk _ P) = ⟨P.n, L⟩ ∧ G ∈ L.diagrams) ∧
        Function.Bijective Φ :=
  ⟨SurfaceLink.exists_isIsotopic_hasGaussDiagram, exists_classMap⟩

end Virtual
