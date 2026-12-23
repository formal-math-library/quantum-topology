import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutBridge
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.MirrorShape

/-!
# The fillers of the mirrored upper row

The maps out of the mirrored configuration over old data are all fillers of its upper right box,
and so of the box of the maximum in the mirrored upper row, from the cell.

## Main results

* `TangleGeneral.DimensionOne.isWeakEquivalence_mirrorBoxFillers`: all fillers of the box.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat
open CobordismLow.Local (hullBoundary)
open CobordismGeneral.Generation (cubeIndex cubeBox)
open TangleGeneral.Values (shape mirrorRegionOver mirrorRegionUpperRight faceBoxBoundary
  upperRightVertices cubeBox_upperRight cubeMirrorOld)
open Canon (mapSpace IsInjectivelyFibrant)

noncomputable section

namespace TangleGeneral.DimensionOne

variable {j : ℕ} {Z : Local.Diagram (j + 2)}

/-- **The maps out of the mirrored configuration over old data are all fillers of the box of the
maximum.** -/
theorem isWeakEquivalence_mirrorBoxFillers (hf : IsInjectivelyFibrant Z) (hS : IsNFoldSegal Z)
    (hc : SatisfiesCSS Z (Fin.last (j + 1)))
    (o : (mapSpace (shape (cubeMirrorOld j)).toDiagram Z) _⦋0⦌)
    {y : (mapSpace (cellEdge (j + 1)) Z) _⦋0⦌}
    (h : (mapSpace.precomp (cellCorner (Generation.cellIndex_eq_cubeIndex j)) Z).app _
      ((mapSpace.precomp (faceBoxBoundary (cubeBox j upperRightVertices)
        fun G hG ↦ (cubeBox_upperRight.2.1 G).2 hG) Z).app _ o) = y) :
    Canon.IsWeakEquivalence (mirrorRegionUpperRight o ≫
      Values.fillersMap (cellCorner_ι (Generation.cellIndex_eq_cubeIndex j)) h) := by
  obtain ⟨h₁, h₂⟩ := isIso_cellCornerMap j (Generation.cellIndex_eq_cubeIndex j)
  exact (Values.isWeakEquivalence_mirrorRegionUpperRight o hf hS hc).comp
    (Values.isWeakEquivalence_fillersMap (cellCorner_ι (Generation.cellIndex_eq_cubeIndex j)) h)

end TangleGeneral.DimensionOne
