import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedMirrorOldRow
import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedMirrorOldValues
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerRowOld
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MirrorRowMotion

/-!
# The mirrored old data of an aligned turn

The lower row of the mirrored configuration is the lower row of the grid of the other chirality.
So the values in two colours along that grid away from the box of the minimum and the values of
the moving row at the end are one piece of mirrored old data.

## Main results

* `TangleGeneral.DimensionOne.rowSelection_mirrorLower`: the cuts and times of the row.
* `TangleGeneral.DimensionOne.exists_mirrorOld_of_motion`: **the mirrored old data.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat HigherBord HigherTangle
open CobordismGeneral.Generation (cubeBox prefixVertices)
open TangleGeneral.Generation (forgetSign IsAligned axisStart signedTurnsVal)
open TangleGeneral.Local (insertAt)
open TangleGeneral.Values (shape shapeMap faceBox cubeMirrorOld)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ}

/-- **The mirrored lower row is the lower row of the grid of the other chirality.** -/
theorem rowSelection_mirrorLower :
    RowSelection false true (gridRow j mirrorLowerRowVertices) :=
  rowSelection_gridRow j (fun x ↦ by fin_cases x <;> rfl) fun _ ↦ rfl

variable {Z : Local.Diagram (j + 1 + 1)} {g : (mapSpace (lowerFaces (j + 1)).toDiagram Z) _⦋0⦌}
  (v : (pullback (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z) : SSet.{0}) _⦋0⦌) {sgn : Bool}

/-- **The mirrored old data of an aligned turn.**  Values on the mirrored lower row times the edge
with the part and the box at the start those of the faces, and mirrored old data which are the grid
in two colours away from the box of the minimum and these values at the end on that row. -/
theorem exists_mirrorOld_of_motion
    (hg : (mapSpace.precomp (facesShifted (halfLower (j + 1)).ι) Z).app _ g =
      (shapeReading (forgetSign 0 (j + 1)) Z (faceEnds (j + 1))).app _ v)
    (hZ : Local.IsTarget Z)
    (ha : IsAligned (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
      (ExtSimplex.vertex 0)).1)
    (hr : signOf sgn * axisStart (signedTurnsVal
      ((pullback.fst (forgetSign 0 (j + 1)) (cappedTurn (j + 1) Z)).app _ v)
      (ExtSimplex.vertex 0)).1 = signOf false) :
    ∃ G : (mapSpace (mapSpace.corep (op (rowIndex j)) ⋙ tensorRight (Δ[1] : SSet.{0})) Z) _⦋0⦌,
      (mapSpace.precomp (Functor.whiskerRight (shape (mirrorLowerRowFaces j)).ι (tensorRight Δ[1]))
          Z).app _ G =
        (mapSpace.precomp (partMotion (isExtremumBox_leftInRow j) sgn mirrorLowerRowFaces_le
          leftInRow_mem_mirrorLowerRowFaces_iff true) Z).app _ g ∧
      (mapSpace.precomp (extremumBox (cubeBox j leftInRow) ≫ insertAt _ (edgeVertex 0)) Z).app _
          G = (mapSpace.precomp (lowerMinimum (j + 1)) Z).app _ g ∧
      ∃ o : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌,
        (mapSpace.precomp (shapeMap (cubeGridMirrorOld_le j)) Z).app _ o =
          (mirrorGridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ (twoColouredAt v) ∧
        (mapSpace.precomp (faceBox (prefixVertices j mirrorLowerRowVertices)
            (cubeMirrorLowerRow_mem j)) Z).app _ o =
          (mapSpace.precomp (insertAt _ (edgeVertex 1)) Z).app _ G := by
  obtain ⟨G, hpart, hbox⟩ := exists_values_mirrorRow sgn hZ g
  obtain ⟨o, ho₁, ho₂⟩ := exists_mirrorOld_of_row
    ((mirrorGridValue (endColours sgn) (basePlanes (j + 1) Bool)).app _ (twoColouredAt v))
    ((mapSpace.precomp (insertAt _ (edgeVertex 1)) Z).app _ G) (by
      rw [← NatTrans.comp_app_apply, ← Canon.mapSpace.precomp_comp, ← Local.whiskerRight_insertAt,
        Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply, hpart, ← NatTrans.comp_app_apply,
        ← Canon.mapSpace.precomp_comp, precomp_partMotion_end (isExtremumBox_leftInRow j) sgn true
          mirrorLowerRowFaces_le leftInRow_mem_mirrorLowerRowFaces_iff
          (isGridIndex_cubePairIndex j) (r := false) v hg rfl rowSelection_mirrorLower ha hr
          (mirrorLowerRowToGrid j ≫ mirrorOldToGrid j)
          (fun x ↦ gridRow_comp mirrorLowerRowVertices x.1.unop)]
      simp only [Canon.mapSpace.precomp_comp, NatTrans.comp_app_apply]
      rfl)
  exact ⟨G, hpart, hbox, o, ho₁, ho₂⟩

end TangleGeneral.DimensionOne
