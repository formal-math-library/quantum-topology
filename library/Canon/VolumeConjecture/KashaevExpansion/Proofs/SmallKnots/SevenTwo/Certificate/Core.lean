import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.GridJoin
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Certificate.CoreData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# The knot `7₂` in the join of two cycles

A grid diagram with nine columns has the word of `7₂` as its closed word, and stellar moves make
its arcs in the join of two cycles a full subcomplex of a smaller triangulation.
-/

namespace VolumeConjecture.Expansion.SevenTwo.Certificate

open Canon Canon.FacetComplex

/-- A grid diagram of the knot `7₂`. -/
def grid : GridDiagram 9 where
  O := ⟨![2, 3, 4, 5, 0, 6, 7, 1, 8], ![4, 7, 0, 1, 2, 3, 5, 6, 8], by decide, by decide⟩
  X := ⟨![0, 1, 7, 2, 4, 8, 3, 6, 5], ![0, 1, 3, 6, 4, 8, 7, 2, 5], by decide, by decide⟩
  O_ne_X := by decide
  pos := by omega

/-- The closed word has 4 strands. -/
theorem numStrands_grid : grid.numStrands = 4 := by decide +kernel

/-- The closed word of the grid diagram is the word of `7₂`. -/
theorem closureWord_grid : grid.closureWord.map (Prod.map Fin.val id) =
    [(0, false), (0, false), (0, false), (1, false), (0, true), (1, false), (2, false), (1, true),
      (2, false)] := by
  decide +kernel

/-- Step 1 is allowed and gives this result. -/
theorem coreStep1 : applyMoves 95 coreMoves1
    (joinFacets 9, grid.joinEdges) = some (coreFacets1, coreEdges1) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem coreStep2 : applyMoves 95 coreMoves2
    (coreFacets1, coreEdges1) = some (coreFacets2, coreEdges2) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem coreStep3 : applyMoves 95 coreMoves3
    (coreFacets2, coreEdges2) = some (fullFacets, fullEdges) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The moves give a homeomorphic pair. -/
theorem isPairHomeomorphic_full :
    IsPairHomeomorphic 95 fullFacets fullEdges (joinFacets 9) grid.joinEdges :=
  ((isPairHomeomorphic_of_applyMoves coreStep3).trans
    (isPairHomeomorphic_of_applyMoves coreStep2)).trans
    (isPairHomeomorphic_of_applyMoves coreStep1)

end VolumeConjecture.Expansion.SevenTwo.Certificate
