import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.GridJoin
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Certificate.CoreData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# The knot `7₄` in the join of two cycles

A grid diagram with eleven columns has the word of `7₄` as its closed word, and stellar moves make
its arcs in the join of two cycles a full subcomplex of a smaller triangulation.
-/

namespace VolumeConjecture.Expansion.SevenFour.Certificate

open Canon Canon.FacetComplex

/-- A grid diagram of the knot `7₄`. -/
def grid : GridDiagram 11 where
  O := ⟨![1, 0, 7, 2, 6, 5, 3, 4, 10, 9, 8],
    ![1, 0, 3, 6, 7, 5, 4, 2, 10, 9, 8], by decide, by decide⟩
  X := ⟨![4, 2, 1, 8, 0, 7, 6, 9, 5, 3, 10],
    ![4, 2, 1, 9, 0, 8, 6, 5, 3, 7, 10], by decide, by decide⟩
  O_ne_X := by decide
  pos := by omega

/-- The closed word has 4 strands. -/
theorem numStrands_grid : grid.numStrands = 4 := by decide +kernel

/-- The closed word of the grid diagram is the word of `7₄`. -/
theorem closureWord_grid : grid.closureWord.map (Prod.map Fin.val id) =
    [(0, true), (0, true), (1, true), (0, false), (1, true), (1, true), (2, true), (1, false),
      (2, true)] := by
  decide +kernel

/-- Step 1 is allowed and gives this result. -/
theorem coreStep1 : applyMoves 110 coreMoves1
    (joinFacets 11, grid.joinEdges) = some (coreFacets1, coreEdges1) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem coreStep2 : applyMoves 110 coreMoves2
    (coreFacets1, coreEdges1) = some (coreFacets2, coreEdges2) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem coreStep3 : applyMoves 110 coreMoves3
    (coreFacets2, coreEdges2) = some (coreFacets3, coreEdges3) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 4 is allowed and gives this result. -/
theorem coreStep4 : applyMoves 110 coreMoves4
    (coreFacets3, coreEdges3) = some (fullFacets, fullEdges) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The moves give a homeomorphic pair. -/
theorem isPairHomeomorphic_full :
    IsPairHomeomorphic 110 fullFacets fullEdges (joinFacets 11) grid.joinEdges :=
  (((isPairHomeomorphic_of_applyMoves coreStep4).trans
    (isPairHomeomorphic_of_applyMoves coreStep3)).trans
    (isPairHomeomorphic_of_applyMoves coreStep2)).trans
    (isPairHomeomorphic_of_applyMoves coreStep1)

end VolumeConjecture.Expansion.SevenFour.Certificate
