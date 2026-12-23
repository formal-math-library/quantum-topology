import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Certificate.DrilledData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFive.Certificate.PathData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Simplifying the coned-off complex of `7₅`

Stellar moves that fix the cone vertex reduce the coned-off complex.
-/

namespace VolumeConjecture.Expansion.SevenFive.Certificate

open Canon.FacetComplex

/-- Step 1 is allowed and gives this result. -/
theorem pathStep1 : applyMoves 112 pathMoves1
    (drilledFacets, apex) = some (pathFacets1, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem pathStep2 : applyMoves 112 pathMoves2
    (pathFacets1, apex) = some (pathFacets2, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem pathStep3 : applyMoves 112 pathMoves3
    (pathFacets2, apex) = some (reducedFacets, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_reduced :
    IsPairHomeomorphic 112 reducedFacets apex drilledFacets apex :=
  ((isPairHomeomorphic_of_applyMoves pathStep3).trans
    (isPairHomeomorphic_of_applyMoves pathStep2)).trans
    (isPairHomeomorphic_of_applyMoves pathStep1)

end VolumeConjecture.Expansion.SevenFive.Certificate
