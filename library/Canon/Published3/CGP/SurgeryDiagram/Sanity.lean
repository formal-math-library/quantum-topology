/-
Tests of the diagrams of a framed link with a coloured ribbon graph in its complement.
-/
import Canon.CGP.SurgeryPresentation
import Canon.Lemmas.CGP.Modification.UnknotDiagram
import Canon.Lemmas.RibbonGraph.RoundAnnulus
import Canon.Published3.CGP.SurgeryDiagram

/-!
# Surgery diagrams with a ribbon graph, tested

* A surgery presentation in the sense of `CGP.IsSurgeryPresentation` is one of a surgery diagram.
* The components of the link are disjoint closed curves in the open cube, and the edges of `L ∪ Ω`
  are those of `L` and those of `Ω`.
* The round annulus is a surgery diagram in two ways: as the link, with the empty graph, and as the
  graph, with the empty link.  A ribbon that is not an annulus is not a component of the link.
-/

namespace Published3.SurgeryDiagramSanity

open CategoryTheory MonoidalCategory RibbonGraphB Set Metric
open QuantumGroup.UnrolledSl2 (WeightModuleB)
open scoped Manifold ContDiff

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

section Presentation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {D : Diagram (Boundary.empty : Boundary C) Boundary.empty} {κ : Fin n → Fin D.graph.ribbons}
  {T : InManifold C o}

/-- The surgery diagram of a surgery presentation of a ribbon graph `T` of a 3-manifold: the diagram
of the presentation, with its annuli over the components of the surgery link. -/
def ofPresentation (h : CGP.IsSurgeryPresentation Tb φ D κ T) : SurgeryDiagram C :=
  ⟨n, D, ⟨κ, h.2.1⟩, fun i => (h.2.2.1 i).1⟩

/-- Every surgery presentation of a ribbon graph of a 3-manifold is one by a surgery diagram. -/
theorem isSurgeryPresentation_ofPresentation (h : CGP.IsSurgeryPresentation Tb φ D κ T) :
    (ofPresentation h).numComponents = n ∧
      CGP.IsSurgeryPresentation Tb φ (ofPresentation h).diagram (ofPresentation h).component T :=
  ⟨rfl, h⟩

end Presentation

/-- Different components of the link have no common point. -/
theorem disjoint_component (X : SurgeryDiagram C) {i j : Fin X.numComponents} (hij : i ≠ j) :
    Disjoint (X.diagram.strand (X.component i) '' Icc 0 1)
      (X.diagram.strand (X.component j) '' Icc 0 1) := by
  rw [disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
  exact hij (X.component.injective (X.diagram.strand_injective _ _ _ _ ht hs h).1.symm)

/-- The components of the link are closed curves. -/
theorem strand_component_one (X : SurgeryDiagram C) (i : Fin X.numComponents) :
    X.diagram.strand (X.component i) 1 = X.diagram.strand (X.component i) 0 := by
  simpa using (X.diagram.annular_periodic _ (X.annular_component i)).1 0

/-- The number of edges of `L ∪ Ω` is the number of components of `L` plus the number of edges of
`Ω`. -/
theorem numComponents_add_card (X : SurgeryDiagram C) :
    X.numComponents + Nat.card ↥(range X.component)ᶜ = X.diagram.graph.ribbons := by
  have h := Set.ncard_add_ncard_compl (range X.component)
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_range_of_injective
    X.component.injective, Nat.card_fin, Nat.card_fin] at h
  exact h

/-- A ribbon of the diagram that is not an annulus is not a component of the link. -/
theorem notMem_range_component (X : SurgeryDiagram C) (ρ : Fin X.diagram.graph.ribbons)
    (h : X.diagram.graph.annular ρ = false) : ρ ∉ range X.component := by
  rintro ⟨i, rfl⟩
  exact Bool.noConfusion (h.symm.trans (X.annular_component i))

/-- The round annulus as a surgery link with one component, together with the empty graph. -/
theorem exists_link (Y : C) :
    ∃ X : SurgeryDiagram C, X.diagram = Diagram.roundAnnulus Y true ∧ X.numComponents = 1 ∧
      Nat.card ↥(range X.component)ᶜ = 0 := by
  refine ⟨⟨1, Diagram.roundAnnulus Y true, Function.Embedding.refl _, fun _ => rfl⟩, rfl, rfl, ?_⟩
  have h := numComponents_add_card
    (⟨1, Diagram.roundAnnulus Y true, Function.Embedding.refl _, fun _ => rfl⟩ : SurgeryDiagram C)
  exact Nat.add_left_cancel (h.trans (Nat.add_zero 1).symm)

/-- The round annulus as a ribbon graph with one edge, together with the empty link. -/
theorem exists_graph (Y : C) :
    ∃ X : SurgeryDiagram C, X.diagram = Diagram.roundAnnulus Y true ∧ X.numComponents = 0 ∧
      Nat.card ↥(range X.component)ᶜ = 1 := by
  refine ⟨⟨0, Diagram.roundAnnulus Y true, Function.Embedding.ofIsEmpty, fun i => i.elim0⟩, rfl,
    rfl, ?_⟩
  have h := numComponents_add_card (⟨0, Diagram.roundAnnulus Y true, Function.Embedding.ofIsEmpty,
    fun i => i.elim0⟩ : SurgeryDiagram C)
  exact (Nat.zero_add _).symm.trans h

/-- A surgery diagram drawn by the round annulus has at most one component: there is one edge only.
-/
theorem numComponents_le_one (r : ℕ) [NeZero r] (X : SurgeryDiagram (WeightModuleB r))
    (Y : WeightModuleB r) (h : X.diagram = Diagram.roundAnnulus Y true) : X.numComponents ≤ 1 := by
  have h1 := numComponents_add_card X
  have h2 : X.diagram.graph.ribbons = 1 := by rw [h]; rfl
  omega

/-- The graph with two coupons, joined by three ribbons, that replaces the unknot in a local
modification has no annulus.  A surgery diagram drawn by it has the empty link. -/
theorem numComponents_modifiedDiagram (r : ℕ) [NeZero r] (X : SurgeryDiagram (WeightModuleB r))
    (P V W : WeightModuleB r) (f : P ⟶ V ⊗ W) (g : V ⊗ W ⟶ P)
    (h : X.diagram = CGP.StandingUnknot.modifiedDiagram f g) : X.numComponents = 0 := by
  by_contra hn
  obtain ⟨n, D, κ, ha⟩ := X
  obtain rfl : D = _ := h
  exact Bool.noConfusion (ha ⟨0, Nat.pos_of_ne_zero hn⟩)

end Published3.SurgeryDiagramSanity
