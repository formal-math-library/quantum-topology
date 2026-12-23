import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphTwist
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe u

open CategoryTheory MonoidalCategory

namespace CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C) (s : B)

/-- Merge is a simple twist of Split as a morphism (Elias–Khovanov p. 19), where `G` satisfies
our reading of relations (3.6), (3.7), stated here as the hypothesis `h36`:
Split, then a cap on the right, is Merge. The representatives are the Split graph and the Split
graph twisted down on the right (two layers), whose value is that of the one-layer Merge graph.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem simpleTwistIn_split_merge
    (h36 : G.split s ▷ G.obj s ≫ (α_ _ _ _).hom ≫ G.obj s ◁ G.cap s ≫ (ρ_ _).hom = G.merge s) :
    PlanarGraph.SimpleTwistIn G
      ⟨[s], [s, s], (.layer [] (GraphPiece.split s) [] (.id _) :
        M.PlanarGraph (SymmetricAlgebra k (Module.Dual k h)) [s] [s, s])⟩
      ⟨[s, s], [s], (.layer [] (GraphPiece.merge s) [] (.id _) :
        M.PlanarGraph (SymmetricAlgebra k (Module.Dual k h)) [s, s] [s])⟩ := by
  refine ⟨_, PlanarGraph.twistDownRight (b := [s])
    (.layer [] (GraphPiece.split s) [] (.id _) :
      M.PlanarGraph (SymmetricAlgebra k (Module.Dual k h)) [s] [s, s]), rfl, ?_,
    .downRight (b := [s]) _⟩
  change StringDiagram.layerHom G.obj [] (GraphPiece.eval G (.split s)) [s] ≫
      StringDiagram.layerHom G.obj [s] (GraphPiece.eval G (.cap s)) [] ≫ 𝟙 _ =
    StringDiagram.layerHom G.obj [] (GraphPiece.eval G (.merge s)) [] ≫ 𝟙 _
  dsimp only [StringDiagram.layerHom, List.nil_append, List.cons_append, List.append_nil,
    StringDiagram.tensorWordAppend, GraphPiece.eval, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, StringDiagram.tensorWord]
  repeat (first | erw [Iso.trans_hom] | erw [Iso.trans_inv] | erw [Iso.symm_hom] |
    erw [Iso.symm_inv] | erw [whiskerLeftIso_hom] | erw [whiskerLeftIso_inv])
  rw [← h36]
  monoidal

/-- A simple twist of morphisms makes the two graphs twists of each other.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem PlanarGraph.SimpleTwistIn.isTwist {d e : (a : List B) × (b : List B) ×
      M.PlanarGraph (SymmetricAlgebra k (Module.Dual k h)) a b}
    (hde : PlanarGraph.SimpleTwistIn G d e) : PlanarGraph.IsTwist G d e := by
  obtain ⟨d', e', hd, he, ht⟩ := hde
  exact .trans _ _ _ (.rel _ _ (.inr ⟨d', hd, rfl⟩))
    (.trans _ _ _ (.rel _ _ (.inl ht)) (.rel _ _ (.inr ⟨e.2.2, he.symm, rfl⟩)))

end CoxeterMatrix
