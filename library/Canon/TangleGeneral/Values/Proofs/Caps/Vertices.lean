import Canon.CobordismLow.DimensionTwo.Proofs.Generation.PairCorner
import Canon.HigherCat.Cell
import Canon.TangleGeneral.Values.Proofs.Shape

/-!
# The vertices of the corner

The left sides of the corner contain all of its vertices.  So a map out of the corner into a
diagram with a summand lies in the summand as soon as its restriction to the left sides does.

## Main results

* `TangleGeneral.Values.labelledFace_vertex_mem_cornerLeft`: the vertices of the faces of the
  corner are faces of the left sides.
-/

open CategoryTheory Simplicial Opposite HigherCat
open CobordismLow.Local (pairIndex pairCorner cornerLeft cornerSides cornerBoundary avoiding)

namespace TangleGeneral.Values

/-- A face with one vertex in each direction lies in the left sides when it lies in the corner. -/
theorem mem_cornerLeft_of_card_le_one {G : CobordismLow.Local.Face 1 pairIndex}
    (hG : G ∈ pairCorner) (h : ∀ i, (G.1 i).card ≤ 1) : G ∈ cornerLeft := by
  have no : ∀ {s : Finset (Fin 4)}, s.card = 2 → ¬ s ⊆ G.1 0 := fun hs hsub => by
    have := (Finset.card_le_card hsub).trans (h 0)
    omega
  exact ⟨⟨⟨hG, fun e => no (by decide) e.2.1⟩, fun e => no (by decide) e.2.1⟩,
    fun e => no (by decide) e.2.1⟩

/-- **The vertices of the corner lie in the left sides.** -/
theorem labelledFace_vertex_mem_cornerLeft {J : (Fin 2 → SimplexCategory)ᵒᵖ}
    (f : op pairIndex ⟶ J) (a : J ⟶ op (zeroIndex 2)) (hf : labelledFace f ∈ pairCorner) :
    labelledFace (f ≫ a) ∈ cornerLeft :=
  mem_cornerLeft_of_card_le_one (pairCorner.lower (labelledFace_comp_le f a) hf) fun _ =>
    Finset.card_image_le

end TangleGeneral.Values
