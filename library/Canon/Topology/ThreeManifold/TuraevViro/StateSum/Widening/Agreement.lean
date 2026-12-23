import Canon.Topology.ThreeManifold.TuraevViro.StateSum

open CategoryTheory MonoidalCategory Set

universe v u₁ u

namespace Topology.CellDecomposition

variable {M : Type u} [TopologicalSpace M] {S : CellDecomposition M}
  {C : Type u₁} [Category.{v} C] [MonoidalCategory C]

/-- The printed equivalence of labelings, over oriented edges: two labelings are equivalent when,
for every oriented edge, their labels on it are isomorphic. Here an oriented edge is a pair
`(e, b)` of a 1-cell and an orientation, labelled by `Labeling.label`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Definition 4.1 (third sentence). -/
def Labeling.PrintedEquivalent [LeftRigidCategory C] (l₁ l₂ : S.Labeling C) : Prop :=
  ∀ x : @CWComplex.cell M _ univ S 1 × Bool, Nonempty (l₁.label x ≅ l₂.label x)

/-- An isomorphism `X ≅ Y` gives an isomorphism of left duals `ᘁX ≅ ᘁY`, by the left adjoint
mates of its two directions. -/
def Labeling.leftDualIsoOfIso [LeftRigidCategory C] {X Y : C} (f : X ≅ Y) :
    (ᘁX : C) ≅ (ᘁY : C) where
  hom := leftAdjointMate f.inv
  inv := leftAdjointMate f.hom
  hom_inv_id := by rw [← comp_leftAdjointMate, f.hom_inv_id, leftAdjointMate_id]
  inv_hom_id := by rw [← comp_leftAdjointMate, f.inv_hom_id, leftAdjointMate_id]

/-- Labelings are equivalent under `Labeling.setoid` exactly when they are equivalent as printed:
isomorphic labels on every oriented edge, both orientations of every 1-cell. -/
theorem Labeling.setoid_iff_printedEquivalent [LeftRigidCategory C] {l₁ l₂ : S.Labeling C} :
    (Labeling.setoid S C).r l₁ l₂ ↔ l₁.PrintedEquivalent l₂ := by
  constructor
  · rintro h ⟨e, b⟩
    obtain ⟨f⟩ := h e
    cases b
    · exact ⟨Labeling.leftDualIsoOfIso f⟩
    · exact ⟨f⟩
  · intro h e
    exact h (e, true)

/-- If `l₁ ≈ l₂` under `Labeling.setoid`, then for every 1-cell `e` and every orientation `b`
the labels `l₁.label (e, b)` and `l₂.label (e, b)` are isomorphic. -/
theorem Labeling.label_iso_of_setoid [LeftRigidCategory C] {l₁ l₂ : S.Labeling C}
    (h : (Labeling.setoid S C).r l₁ l₂) (e : @CWComplex.cell M _ univ S 1) (b : Bool) :
    Nonempty (l₁.label (e, b) ≅ l₂.label (e, b)) :=
  Labeling.setoid_iff_printedEquivalent.mp h (e, b)

/-- A labeling is *printed simple* if the label of every oriented edge is a simple object.
Here an oriented edge is a pair `(e, b)` of a 1-cell and an orientation, labelled by
`Labeling.label`.
See more: kirillov-balsam-turaev-viro-extended-tqft, Definition 4.1 (second sentence). -/
def Labeling.PrintedSimple [LeftRigidCategory C] [Preadditive C] (l : S.Labeling C) : Prop :=
  ∀ x : @CWComplex.cell M _ univ S 1 × Bool, Simple (l.label x)

/-- In a left rigid category in which the left dual of a simple object is simple, a simple
labeling has a simple label on every oriented edge, for both orientations of every 1-cell. -/
theorem Labeling.simple_label_of_isSimple [LeftRigidCategory C] [Preadditive C]
    (hdual : ∀ X : C, Simple X → Simple (ᘁX : C)) {l : S.Labeling C} (h : l.IsSimple)
    (e : @CWComplex.cell M _ univ S 1) (b : Bool) : Simple (l.label (e, b)) := by
  cases b
  · exact hdual (l e) (h e)
  · exact h e

/-- In a left rigid category in which the left dual of a simple object is simple, a labeling is
simple exactly when it is simple as printed, on every oriented edge. -/
theorem Labeling.isSimple_iff_printedSimple [LeftRigidCategory C] [Preadditive C]
    (hdual : ∀ X : C, Simple X → Simple (ᘁX : C)) {l : S.Labeling C} :
    l.IsSimple ↔ l.PrintedSimple :=
  ⟨fun h x => Labeling.simple_label_of_isSimple hdual h x.1 x.2, fun h e => h (e, true)⟩

end Topology.CellDecomposition
