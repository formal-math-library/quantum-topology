import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapeBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.ShapePieces
import Canon.TangleGeneral.DimensionOne.Proofs.Origin
import Canon.TangleGeneral.Values.Proofs.BirthPath.UnitData

/-!
# The near piece of the shape of a birth

The whole long cell at the start of the edge lies in the shape of a birth, and the cell of the
paths at the start is its long edge.  The selections missing an end include in it locally, and
maps into their values are determined on the two halves and on the boundary of these.

## Main definitions

* `TangleGeneral.DimensionOne.nearPiece k`: the long cell at the start, in the shape.
* `TangleGeneral.DimensionOne.doubleTimeFace k`, `doubleTimeEdge k`: the cell and its boundary as
  the long edge of the long cell.

## Main results

* `TangleGeneral.DimensionOne.otherEndCell_boundaryToShape`: the cell at the start in the shape.
* `TangleGeneral.DimensionOne.isLocal_nonSpanning_longCell`: missing an end is local.
* `TangleGeneral.DimensionOne.precomp_nonSpanning_ext`: equality from the halves.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open TangleGeneral.Local (Diagram Sub nonSpanning IsLocal isLocal_nonSpanning)
open TangleGeneral.Values (otherEndCell)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (k : ℕ)

/-- **The long cell at the start, in the shape.** -/
def nearPiece : representable.{0} (longCell k) ⟶ (birthShape k).toDiagram :=
  Sub.lift (shapeStart k) (birthShape k) fun g ↦ Or.inl ⟨atStart_shapeStart k g, trivial⟩

/-- The cell as the long edge of the long cell, on representables. -/
def doubleTimeFace : representable.{0} (cellIndex (k + 1) (k + 1)) ⟶
    representable.{0} (longCell k) :=
  Functor.whiskerRight (Functor.whiskerRight (yoneda.map (doubleTime k)) uliftFunctor.{0, 0})
    (SimplicialObject.const (Type 0))

/-- **The cell at the start of the edge is the long edge of the near piece.** -/
theorem otherEndCell_boundaryToShape :
    otherEndCell (cellIndex (k + 1) (k + 1)) 1 ≫ boundaryToShape k =
      doubleTimeFace k ≫ nearPiece k :=
  rfl

variable {k}

/-- A selection of the cell which is not surjective doubles to one missing an end. -/
theorem mem_nonSpanning_doubleTimeFace {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ} (g : ((cellEdge k).obj K).obj l) :
    (nonSpanning (longCell k)).Mem
      (((cellEdgeι k ≫ doubleTimeFace k).app K).app l g) := by
  obtain ⟨⟨g⟩, hg⟩ := g
  -- the same selection over the whole edge misses an end in the shape
  rcases mem_birthShape_doubleTimeMap (k := k) (K := K) (l := op ⦋1⦌)
    (z := (⟨g⟩, Canon.mapSpace.idSimplex (op ⦋1⦌))) (Or.inl hg) with ⟨h, -⟩ | ⟨-, h | h⟩
  · exact absurd (h (1 : Fin 2)) (one_ne_zero (α := Fin 2))
  · exact absurd (h (0 : Fin 2)) (zero_ne_one (α := Fin 2))
  · exact h

variable (k)

/-- **The boundary of the cell among the selections which miss an end.** -/
def doubleTimeEdge : cellEdge k ⟶ (nonSpanning (longCell k)).toDiagram :=
  Sub.lift (cellEdgeι k ≫ doubleTimeFace k) (nonSpanning (longCell k))
    mem_nonSpanning_doubleTimeFace

/-- The boundary of the cell sits in the near piece as that of the cell. -/
theorem cellEdgeι_doubleTimeFace :
    cellEdgeι k ≫ doubleTimeFace k = doubleTimeEdge k ≫ (nonSpanning (longCell k)).ι :=
  rfl

/-- **Missing an end is local in the long cell.** -/
theorem isLocal_nonSpanning_longCell : IsLocal (nonSpanning (longCell k)).ι :=
  isLocal_nonSpanning (i := Fin.last k) (len_longCell_last k).ge

/-- A half misses an end. -/
theorem mem_nonSpanning_halfFace (b : Bool) {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    (g : ((representable.{0} (cellIndex (k + 1) (k + 1))).obj K).obj l) :
    (nonSpanning (longCell k)).Mem (((halfFace k b).app K).app l g) := by
  have h := mem_birthShapeSplit_halfPieces (K := K) (l := l) ⟨b, g⟩
  rcases h with ⟨-, h⟩ | ⟨-, h | h⟩
  · exact h
  · exact absurd ((h 0).symm.trans (atStart_shapeStart k _ 0)) one_ne_zero
  · exact h

/-- A half among the selections which miss an end. -/
def halfNonSpanning (b : Bool) : representable.{0} (cellIndex (k + 1) (k + 1)) ⟶
    (nonSpanning (longCell k)).toDiagram :=
  Sub.lift (halfFace k b) (nonSpanning (longCell k)) (mem_nonSpanning_halfFace k b)

/-- **Maps to values on the selections which miss an end are determined on the halves and their
boundary.** -/
theorem precomp_nonSpanning_ext {Z : Diagram (k + 1)} {L : SSet.{0}}
    {f f' : L ⟶ mapSpace (nonSpanning (longCell k)).toDiagram Z}
    (h : ∀ b, f ≫ mapSpace.precomp (halfNonSpanning k b) Z =
      f' ≫ mapSpace.precomp (halfNonSpanning k b) Z)
    (h' : f ≫ mapSpace.precomp (Sub.homOfLE (halvesBoundary_le k)) Z =
      f' ≫ mapSpace.precomp (Sub.homOfLE (halvesBoundary_le k)) Z) :
    f = f' := by
  refine NatTrans.ext (funext fun l ↦ ?_)
  ext x
  refine NatTrans.ext (funext fun K ↦ NatTrans.ext (funext fun m ↦ ?_))
  ext ⟨⟨g, hg⟩, s⟩
  by_cases hb : (halvesBoundary k).Mem g
  · exact congrArg (fun φ : L ⟶ _ ↦ ((φ.app l x).app K).app m (⟨g, hb⟩, s)) h'
  · obtain ⟨b, y, rfl⟩ := exists_halfFace_eq hg hb
    exact congrArg (fun φ : L ⟶ _ ↦ ((φ.app l x).app K).app m (y, s)) (h b)

end TangleGeneral.DimensionOne
