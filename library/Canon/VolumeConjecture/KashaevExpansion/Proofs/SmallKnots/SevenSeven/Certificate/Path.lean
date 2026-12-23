import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Certificate.DrilledData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenSeven.Certificate.PathData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Simplifying the coned-off complex of `7₇`

Stellar moves that fix the cone vertex reduce the coned-off complex.
-/

namespace VolumeConjecture.Expansion.SevenSeven.Certificate

open Canon.FacetComplex

/-- Step 1 is allowed and gives this result. -/
theorem pathStep1 : applyMoves 134 pathMoves1
    (drilledFacets, apex) = some (pathFacets1, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem pathStep2 : applyMoves 134 pathMoves2
    (pathFacets1, apex) = some (pathFacets2, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem pathStep3 : applyMoves 134 pathMoves3
    (pathFacets2, apex) = some (pathFacets3, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 4 is allowed and gives this result. -/
theorem pathStep4 : applyMoves 134 pathMoves4
    (pathFacets3, apex) = some (pathFacets4, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 5 is allowed and gives this result. -/
theorem pathStep5 : applyMoves 134 pathMoves5
    (pathFacets4, apex) = some (pathFacets5, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 6 is allowed and gives this result. -/
theorem pathStep6 : applyMoves 134 pathMoves6
    (pathFacets5, apex) = some (reducedFacets, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_reduced :
    IsPairHomeomorphic 134 reducedFacets apex drilledFacets apex :=
  (((((isPairHomeomorphic_of_applyMoves pathStep6).trans
    (isPairHomeomorphic_of_applyMoves pathStep5)).trans
    (isPairHomeomorphic_of_applyMoves pathStep4)).trans
    (isPairHomeomorphic_of_applyMoves pathStep3)).trans
    (isPairHomeomorphic_of_applyMoves pathStep2)).trans
    (isPairHomeomorphic_of_applyMoves pathStep1)

end VolumeConjecture.Expansion.SevenSeven.Certificate
