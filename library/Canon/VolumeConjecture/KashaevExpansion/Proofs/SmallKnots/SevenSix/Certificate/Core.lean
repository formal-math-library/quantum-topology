import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.GridJoin
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Certificate.CoreData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# The knot `7₆` in the join of two cycles

A grid diagram with nine columns has the word of `7₆` as its closed word, and stellar moves make
its arcs in the join of two cycles a full subcomplex of a smaller triangulation.
-/

namespace VolumeConjecture.Expansion.SevenSix.Certificate

open Canon Canon.FacetComplex

/-- A grid diagram of the knot `7₆`. -/
def grid : GridDiagram 9 where
  O := ⟨![2, 5, 3, 4, 0, 6, 7, 1, 8], ![4, 7, 0, 2, 3, 1, 5, 6, 8], by decide, by decide⟩
  X := ⟨![0, 1, 7, 2, 3, 8, 5, 6, 4], ![0, 1, 3, 4, 8, 6, 7, 2, 5], by decide, by decide⟩
  O_ne_X := by decide
  pos := by omega

/-- The closed word has 4 strands. -/
theorem numStrands_grid : grid.numStrands = 4 := by decide +kernel

/-- The closed word of the grid diagram is the word of `7₆`. -/
theorem closureWord_grid : grid.closureWord.map (Prod.map Fin.val id) =
    [(0, false), (0, false), (1, true), (0, false), (2, false), (1, true), (2, false)] := by
  decide +kernel

/-- Step 1 is allowed and gives this result. -/
theorem coreStep1 : applyMoves 102 coreMoves1
    (joinFacets 9, grid.joinEdges) = some (coreFacets1, coreEdges1) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem coreStep2 : applyMoves 102 coreMoves2
    (coreFacets1, coreEdges1) = some (coreFacets2, coreEdges2) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem coreStep3 : applyMoves 102 coreMoves3
    (coreFacets2, coreEdges2) = some (coreFacets3, coreEdges3) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 4 is allowed and gives this result. -/
theorem coreStep4 : applyMoves 102 coreMoves4
    (coreFacets3, coreEdges3) = some (fullFacets, fullEdges) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The moves give a homeomorphic pair. -/
theorem isPairHomeomorphic_full :
    IsPairHomeomorphic 102 fullFacets fullEdges (joinFacets 9) grid.joinEdges :=
  (((isPairHomeomorphic_of_applyMoves coreStep4).trans
    (isPairHomeomorphic_of_applyMoves coreStep3)).trans
    (isPairHomeomorphic_of_applyMoves coreStep2)).trans
    (isPairHomeomorphic_of_applyMoves coreStep1)

end VolumeConjecture.Expansion.SevenSix.Certificate
