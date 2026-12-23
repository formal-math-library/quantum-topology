import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.GridJoin
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixThree.Certificate.CoreData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# The knot `6₃` in the join of two cycles

A grid diagram with eight columns has the word of `6₃` as its closed word, and stellar moves make
its arcs in the join of two cycles a full subcomplex of a smaller triangulation.
-/

namespace VolumeConjecture.Expansion.SixThree.Certificate

open Canon Canon.FacetComplex

/-- A grid diagram of the knot `6₃`. -/
def grid : GridDiagram 8 where
  O := ⟨![2, 4, 3, 7, 6, 0, 5, 1], ![5, 7, 0, 2, 1, 6, 4, 3], by decide, by decide⟩
  X := ⟨![0, 1, 5, 4, 2, 3, 7, 6], ![0, 1, 4, 5, 3, 2, 7, 6], by decide, by decide⟩
  O_ne_X := by decide
  pos := by omega

/-- The closed word has 3 strands. -/
theorem numStrands_grid : grid.numStrands = 3 := by decide +kernel

/-- The closed word of the grid diagram is the word of `6₃`. -/
theorem closureWord_grid : grid.closureWord.map (Prod.map Fin.val id) =
    [(0, false), (0, false), (1, true), (0, false), (1, true), (1, true)] := by
  decide +kernel

/-- Step 1 is allowed and gives this result. -/
theorem coreStep1 : applyMoves 92 coreMoves1
    (joinFacets 8, grid.joinEdges) = some (coreFacets1, coreEdges1) :=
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
    IsPairHomeomorphic 92 fullFacets fullEdges (joinFacets 8) grid.joinEdges :=
  ((isPairHomeomorphic_of_applyMoves coreStep3).trans
    (isPairHomeomorphic_of_applyMoves coreStep2)).trans
    (isPairHomeomorphic_of_applyMoves coreStep1)

end VolumeConjecture.Expansion.SixThree.Certificate
