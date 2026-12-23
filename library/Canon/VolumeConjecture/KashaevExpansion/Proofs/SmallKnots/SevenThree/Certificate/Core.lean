import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.GridJoin
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenThree.Certificate.CoreData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# The knot `7₃` in the join of two cycles

A grid diagram with ten columns has the word of `7₃` as its closed word, and stellar moves make
its arcs in the join of two cycles a full subcomplex of a smaller triangulation.
-/

namespace VolumeConjecture.Expansion.SevenThree.Certificate

open Canon Canon.FacetComplex

/-- A grid diagram of the knot `7₃`. -/
def grid : GridDiagram 10 where
  O := ⟨![4, 3, 2, 1, 0, 6, 5, 9, 8, 7], ![4, 3, 2, 1, 0, 6, 5, 9, 8, 7], by decide, by decide⟩
  X := ⟨![7, 5, 4, 3, 2, 1, 8, 6, 0, 9], ![8, 5, 4, 3, 2, 1, 7, 0, 6, 9], by decide, by decide⟩
  O_ne_X := by decide
  pos := by omega

/-- The closed word has 3 strands. -/
theorem numStrands_grid : grid.numStrands = 3 := by decide +kernel

/-- The closed word of the grid diagram is the word of `7₃`. -/
theorem closureWord_grid : grid.closureWord.map (Prod.map Fin.val id) =
    [(0, true), (0, true), (0, true), (0, true), (0, true), (1, true), (0, false), (1, true)] := by
  decide +kernel

/-- Step 1 is allowed and gives this result. -/
theorem coreStep1 : applyMoves 92 coreMoves1
    (joinFacets 10, grid.joinEdges) = some (coreFacets1, coreEdges1) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem coreStep2 : applyMoves 92 coreMoves2
    (coreFacets1, coreEdges1) = some (coreFacets2, coreEdges2) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem coreStep3 : applyMoves 92 coreMoves3
    (coreFacets2, coreEdges2) = some (fullFacets, fullEdges) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The moves give a homeomorphic pair. -/
theorem isPairHomeomorphic_full :
    IsPairHomeomorphic 92 fullFacets fullEdges (joinFacets 10) grid.joinEdges :=
  ((isPairHomeomorphic_of_applyMoves coreStep3).trans
    (isPairHomeomorphic_of_applyMoves coreStep2)).trans
    (isPairHomeomorphic_of_applyMoves coreStep1)

end VolumeConjecture.Expansion.SevenThree.Certificate
