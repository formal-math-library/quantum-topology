import Canon.Virtual.GaussDiagramOf.Statements
import Canon.Bridge.Proofs.Virtual.GaussMoves
import Canon.Bridge.Proofs.Virtual.LinkClass
import Canon.Bridge.Proofs.Virtual.PlaneDiagram
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.GaussDiagram.PlaneDiagram
import Canon.Lemmas.GaussDiagram.PlaneReidemeister
import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Knot.GaussMovesLift
import Canon.Other.Proofs.Lemmas.Knot.ProjectionPlanar
import Canon.Other.Proofs.Lemmas.Knot.VirtualDiagram.Codes

/-!
# Classical knots and links embed into virtual knots and links: proofs

Reidemeister's theorem makes the virtual link of a link well defined.  Conversely the codes of
plane diagrams with virtually equivalent Gauss diagrams are joined by moves through planar codes,
so that the links are equivalent; Reidemeister's theorem, applied again, gives a chain of moves
through realizable Gauss diagrams.
-/

open scoped Manifold

-- the charts of `ℝ³` are its identity chart, as in the statements
attribute [local instance 2000] chartedSpaceSelf

namespace Virtual

variable {n : ℕ}

/-- The parametrized links with `n` components in `ℝ³`. -/
private abbrev R3Link (n : ℕ) : Type :=
  Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n

/-- Every link has a plane diagram with a Gauss diagram. -/
theorem exists_diagram_gaussDiagram (L : R3Link n) :
    ∃ (D : Diagram.PlaneDiagram n) (G : GaussDiagramB n),
      D.IsDiagramOf L ∧ D.HasGaussDiagram G := by
  obtain ⟨D, hD⟩ := L.exists_isDiagramOf
  obtain ⟨G, ends, θ, h⟩ := D.exists_gaussDiagram fun i s _ _ => D.localWrithe (D i s) = 1
  exact ⟨D, G, hD, ends, θ, h⟩

/-- Gauss diagrams of diagrams of equivalent links are joined through realizable diagrams. -/
theorem realizableEquiv_of_equivalent {L L' : R3Link n} (h : L.Equivalent L')
    {D D' : Diagram.PlaneDiagram n} {G G' : GaussDiagramB n} (hD : D.IsDiagramOf L)
    (hD' : D'.IsDiagramOf L') (hG : D.HasGaussDiagram G) (hG' : D'.HasGaussDiagram G') :
    G.RealizableEquiv G' := by
  obtain ⟨K, hK, hP⟩ := hD
  obtain ⟨K', hK', hP'⟩ := hD'
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨G₂, hG₂, hiso⟩ := hG.exists_reindex σ
  have hP₂ : (D.reindex σ).IsProjectionOf (K.reindex σ) :=
    ⟨fun i t => hP.1 (σ i) t, fun i j s t he hne =>
      hP.2 (σ i) (σ j) s t he fun h' => hne (Diagram.PlaneDiagram.sameParam_of_apply h')⟩
  obtain ⟨hr, hr', hchain⟩ := Diagram.realizableEquiv_of_isotopic
    ((hK.reindex σ).symm.trans (hσ.trans hK')) hP₂ hP' hG₂ hG'
  exact ⟨⟨D, hG⟩, hr', .trans _ _ _ (.rel _ _ ⟨⟨D, hG⟩, hr, Or.inl hiso⟩) hchain⟩

/-- A chain through realizable diagrams is a chain of moves. -/
theorem virtualEquiv_of_realizableEquiv {G G' : GaussDiagramB n} (h : G.RealizableEquiv G') :
    G.VirtualEquiv G' :=
  Relation.EqvGen.mono (fun _ _ h => h.2.2) _ _ h.2.2

/-- Links with diagrams whose Gauss diagrams are virtually equivalent are equivalent. -/
theorem equivalent_of_virtualEquiv {L L' : R3Link n} {D D' : Diagram.PlaneDiagram n}
    {G G' : GaussDiagramB n} (hD : D.IsDiagramOf L) (hD' : D'.IsDiagramOf L')
    (hG : D.HasGaussDiagram G) (hG' : D'.HasGaussDiagram G') (h : G.VirtualEquiv G') :
    L.Equivalent L' := by
  obtain ⟨K, hK, hP⟩ := hD
  obtain ⟨K', hK', hP'⟩ := hD'
  have hC := G.isProjectionOf_toSuccessor hG hP
  have hC' := G'.isProjectionOf_toSuccessor hG' hP'
  have hR := Canon.LinkDiagram.reidemeisterEquiv_of_isVirtuallyEquivalent hC.isPlanar hC'.isPlanar
    (by simpa only [Canon.GaussDiagram.gaussDiagram_toLinkDiagram_eq] using h.toSuccessor)
  exact (hK.equivalent.trans (Knot.Link.equivalent_of_isIsotopic_toPeriodOne
    (hR.isIsotopic_of_represents ⟨_, K.toPeriodOne.isIsotopic_refl, hC⟩
      ⟨_, K'.toPeriodOne.isIsotopic_refl, hC'⟩))).trans hK'.symm.equivalent

/-- The virtual link of a link: the class of the Gauss diagram of one of its diagrams. -/
noncomputable def virtualOf (L : R3Link n) : VirtualLink n :=
  linkClass (exists_diagram_gaussDiagram L).choose_spec.choose

/-- The Gauss diagram of every diagram of a link lies in its virtual link. -/
theorem mem_virtualOf {L : R3Link n} {D : Diagram.PlaneDiagram n} {G : GaussDiagramB n}
    (hD : D.IsDiagramOf L) (hG : D.HasGaussDiagram G) : G ∈ (virtualOf L).diagrams :=
  virtualEquiv_of_realizableEquiv <| realizableEquiv_of_equivalent (.refl L)
    (exists_diagram_gaussDiagram L).choose_spec.choose_spec.1 hD
    (exists_diagram_gaussDiagram L).choose_spec.choose_spec.2 hG

/-- Links have one virtual link exactly when they are equivalent. -/
theorem virtualOf_eq_iff {L L' : R3Link n} : virtualOf L = virtualOf L' ↔ L.Equivalent L' := by
  obtain ⟨D, G, hD, hG⟩ := exists_diagram_gaussDiagram L
  obtain ⟨D', G', hD', hG'⟩ := exists_diagram_gaussDiagram L'
  have hm := mem_virtualOf hD hG
  have hm' := mem_virtualOf hD' hG'
  refine ⟨fun h => equivalent_of_virtualEquiv hD hD' hG hG'
    (((virtualOf L').mem_iff G (h ▸ hm) G').1 hm'), fun h => ?_⟩
  have hGG := virtualEquiv_of_realizableEquiv (realizableEquiv_of_equivalent h hD hD' hG hG')
  have e : (virtualOf L).diagrams = (virtualOf L').diagrams := Set.ext fun A =>
    ((virtualOf L).mem_iff G hm A).trans
      (((virtualOf L').mem_iff G' hm' A).trans
        ⟨fun hA => .trans _ _ _ hGG hA, fun hA => .trans _ _ _ (.symm _ _ hGG) hA⟩).symm
  revert e
  rcases virtualOf L with ⟨s, _, _⟩
  rcases virtualOf L' with ⟨t, _, _⟩
  rintro rfl
  rfl

/-- The proposition that classical knots embed into virtual knots.

Route: departs from the sources. The book only asserts that a chain of moves can be changed to one
through realisable diagrams; Goussarov, Polyak and Viro, whom it cites, recover a classical knot
from its group with the peripheral subgroup by Waldhausen's theorem, and that is not used. Here
plane diagrams exist by general position (`Knot.Link.exists_isDiagramOf`); the map is well defined
by Reidemeister's theorem (`Diagram.realizableEquiv_of_isotopic`); it is injective by peak reduction
of virtual moves between planar codes
(`Canon.LinkDiagram.reidemeisterEquiv_of_isVirtuallyEquivalent`) with the theorems of Alexander and
Markov (`Canon.LinkDiagram.ReidemeisterEquiv.isIsotopic_of_represents`); the chain through
realizable diagrams then follows from Reidemeister's theorem for links that project onto the two
diagrams. -/
theorem classical_knots_embed_into_virtual_knots_proved :
    (∀ K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      ∃ (D : Diagram.PlaneDiagram 1) (G : GaussDiagramB 1),
        D.IsDiagramOf K ∧ D.HasGaussDiagram G) ∧
    (∃ φ : Quot (Knot.Link.IsotopicB (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := 1)) → VirtualLink 1,
      (∀ (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
          (D : Diagram.PlaneDiagram 1) (G : GaussDiagramB 1),
          D.IsDiagramOf K → D.HasGaussDiagram G → G ∈ (φ (Quot.mk _ K)).diagrams) ∧
        Function.Injective φ) ∧
    ∀ G G' : GaussDiagramB 1, G.IsRealizable → G'.IsRealizable → G.VirtualEquiv G' →
      G.RealizableEquiv G' := by
  refine ⟨exists_diagram_gaussDiagram,
    ⟨Quot.lift virtualOf fun _ _ h => virtualOf_eq_iff.2 h.equivalent,
      fun _ _ _ => mem_virtualOf, ?_⟩, ?_⟩
  · rintro ⟨K⟩ ⟨K'⟩ h
    exact Quot.sound (Knot.Link.equivalent_iff_isotopic.1 (virtualOf_eq_iff.1 h))
  · rintro G G' ⟨D, hG⟩ ⟨D', hG'⟩ h
    obtain ⟨K, hK⟩ := D.exists_isDiagramOf
    obtain ⟨K', hK'⟩ := D'.exists_isDiagramOf
    exact realizableEquiv_of_equivalent (equivalent_of_virtualEquiv hK hK' hG hG' h) hK hK' hG hG'

/-- The corollary that classical links embed into virtual links.

Route: not from the uniqueness of irreducible representatives in thickened surfaces, which the
source uses.  Plane diagrams exist by general position (`Knot.Link.exists_isDiagramOf`), the map
is well defined by Reidemeister's theorem (`Diagram.realizableEquiv_of_isotopic`), and links with
virtually equivalent diagrams are equivalent by peak reduction
(`Canon.LinkDiagram.reidemeisterEquiv_of_isVirtuallyEquivalent`) and the theorems of Alexander
and Markov (`Canon.LinkDiagram.ReidemeisterEquiv.isIsotopic_of_represents`). -/
theorem classical_links_embed_into_virtual_links_proved (n : ℕ) :
    (∀ (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
        (D D' : Diagram.PlaneDiagram n) (G G' : GaussDiagramB n),
        D.IsDiagramOf L → D'.IsDiagramOf L' → D.HasGaussDiagram G → D'.HasGaussDiagram G' →
          G.VirtualEquiv G' → L.Equivalent L') ∧
    (∀ L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
      ∃ (D : Diagram.PlaneDiagram n) (G : GaussDiagramB n),
        D.IsDiagramOf L ∧ D.HasGaussDiagram G) ∧
    ∃ φ : Quot (Knot.Link.Equivalent (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
        (M := EuclideanSpace ℝ (Fin 3)) (n := n)) → VirtualLink n,
      (∀ (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (D : Diagram.PlaneDiagram n) (G : GaussDiagramB n),
          D.IsDiagramOf L → D.HasGaussDiagram G → G ∈ (φ (Quot.mk _ L)).diagrams) ∧
        Function.Injective φ := by
  refine ⟨fun _ _ _ _ _ _ => equivalent_of_virtualEquiv, exists_diagram_gaussDiagram,
    Quot.lift virtualOf fun _ _ h => virtualOf_eq_iff.2 h, fun _ _ _ => mem_virtualOf, ?_⟩
  rintro ⟨L⟩ ⟨L'⟩ h
  exact Quot.sound (virtualOf_eq_iff.1 h)

end Virtual
