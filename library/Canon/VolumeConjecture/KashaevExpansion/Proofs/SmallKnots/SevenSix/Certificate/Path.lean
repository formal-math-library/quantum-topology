import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Certificate.DrilledData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSix.Certificate.PathData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Simplifying the coned-off complex of `7₆`

Stellar moves that fix the cone vertex reduce the coned-off complex.
-/

namespace VolumeConjecture.Expansion.SevenSix.Certificate

open Canon.FacetComplex

/-- Step 1 is allowed and gives this result. -/
theorem pathStep1 : applyMoves 102 pathMoves1
    (drilledFacets, apex) = some (pathFacets1, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem pathStep2 : applyMoves 102 pathMoves2
    (pathFacets1, apex) = some (pathFacets2, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem pathStep3 : applyMoves 102 pathMoves3
    (pathFacets2, apex) = some (pathFacets3, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 4 is allowed and gives this result. -/
theorem pathStep4 : applyMoves 102 pathMoves4
    (pathFacets3, apex) = some (reducedFacets, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_reduced :
    IsPairHomeomorphic 102 reducedFacets apex drilledFacets apex :=
  (((isPairHomeomorphic_of_applyMoves pathStep4).trans
    (isPairHomeomorphic_of_applyMoves pathStep3)).trans
    (isPairHomeomorphic_of_applyMoves pathStep2)).trans
    (isPairHomeomorphic_of_applyMoves pathStep1)

end VolumeConjecture.Expansion.SevenSix.Certificate
