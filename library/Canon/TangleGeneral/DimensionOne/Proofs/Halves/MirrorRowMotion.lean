import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedMirrorOldRow
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerRowMotion

/-!
# The values of the moving lower row of the mirrored configuration

In the mirrored configuration the box of the minimum is on the left of the lower row.  So values
on the faces of the halves with the centred minimum extend to values on this row times the edge
which are those values on the faces away from the box and that minimum on the box at the start.

## Main results

* `TangleGeneral.DimensionOne.exists_values_mirrorRow`: **values on the moving row.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open CobordismLow.Local (Face hullBoundary topFace embFace pullFaces)
open CobordismGeneral.Generation (cubeIndex cubeBox prefixVertices)
open TangleGeneral.Local (insertAt)
open TangleGeneral.Values (Faces shape)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

/-- The left box of the mirrored lower row is the box of the minimum. -/
theorem mirrorLowerRow_leftInRow (j : ℕ) (i : Fin (j + 2)) (x : Fin 2) :
    prefixVertices j mirrorLowerRowVertices i (cubeBox j leftInRow i x) =
      cubeBox j mirrorCornerVertices i x := by
  induction j with
  | zero => fin_cases i <;> fin_cases x <;> rfl
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i

variable {j : ℕ}

/-- The faces with the box are those of the row which miss an end. -/
theorem mirrorLowerRow_mem_cubeGridMirrorCell_iff (G : Face 1 (rowIndex j)) :
    embFace (prefixVertices j mirrorLowerRowVertices) (Function.Embedding.refl (Fin 1)) G ∈
      cubeGridMirrorCell j ↔ G ∈ hullBoundary 1 (rowIndex j) :=
  (CobordismLow.Local.mem_pullFaces _ _).symm.trans (SetLike.ext_iff.1
    (CobordismGeneral.Generation.pullFaces_cubeWith_eq _ _ Values.reflectFaces_pairOld_le
      mirrorLowerRow_mem (reflectFaces_gridCellFaces ▸
        CobordismGeneral.Generation.pullFaces_inf_avoiding mirrorLowerRow_mem rfl rfl)) G)

/-- The part misses an end. -/
theorem mirrorLowerRowFaces_le : mirrorLowerRowFaces j ≤ hullBoundary 1 (rowIndex j) := fun G hG ↦
  (mirrorLowerRow_mem_cubeGridMirrorCell_iff G).1
    (cubeGridMirrorOld_le_cell j ((CobordismLow.Local.mem_pullFaces _ _).1 hG))

/-- The box meets the part in its boundary. -/
theorem leftInRow_mem_mirrorLowerRowFaces_iff (G : Face 1 (cubeIndex (j + 2))) :
    embFace (q := cubeIndex (j + 2)) (cubeBox j leftInRow) (Function.Embedding.refl (Fin 1)) G ∈
      mirrorLowerRowFaces j ↔ G ∈ hullBoundary 1 (cubeIndex (j + 2)) := by
  rw [CobordismLow.Local.mem_pullFaces,
    embFace_embFace_eq (mirrorLowerRow_leftInRow j)]
  exact cubeBox_mirrorCorner.2.1 G

/-- The box misses an end of the row. -/
theorem mirrorLowerRow_leftInRow_mem_hullBoundary :
    embFace (q := cubeIndex (j + 2)) (cubeBox j leftInRow) (Function.Embedding.refl (Fin 1))
      (topFace 1 _) ∈ hullBoundary 1 (rowIndex j) := by
  rw [← mirrorLowerRow_mem_cubeGridMirrorCell_iff,
    embFace_embFace_eq (mirrorLowerRow_leftInRow j)]
  exact cubeBox_mirrorCorner.1

variable {Z : Local.Diagram (j + 2)} (sgn : Bool)

/-- **Values on the moving lower row of the mirrored configuration.** -/
theorem exists_values_mirrorRow (hZ : Local.IsTarget Z)
    (g : (mapSpace (lowerFaces (j + 1)).toDiagram Z) _⦋0⦌) :
    ∃ G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌,
      (mapSpace.precomp (Functor.whiskerRight (shape (mirrorLowerRowFaces j)).ι (tensorRight Δ[1]))
          Z).app _ G =
        (mapSpace.precomp (partMotion (isExtremumBox_leftInRow j) sgn mirrorLowerRowFaces_le
          leftInRow_mem_mirrorLowerRowFaces_iff true) Z).app _ g ∧
      (mapSpace.precomp (extremumBox (cubeBox j leftInRow) ≫ insertAt _ (edgeVertex 0)) Z).app _
          G = (mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ g :=
  exists_values_rowMotion _ sgn _ _ mirrorLowerRow_leftInRow_mem_hullBoundary
    (fun _ hG ↦ mem_pullFaces_or_le (mirrorLowerRow_leftInRow j) cubeBox_mirrorCorner.2.2
      ((mirrorLowerRow_mem_cubeGridMirrorCell_iff _).2 hG)) hZ g

end TangleGeneral.DimensionOne
