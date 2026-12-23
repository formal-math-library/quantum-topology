import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Certificate.DrilledData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixTwo.Certificate.PathData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Simplifying the coned-off complex of `6₂`

Stellar moves that fix the cone vertex reduce the coned-off complex.
-/

namespace VolumeConjecture.Expansion.SixTwo.Certificate

open Canon.FacetComplex

/-- Step 1 is allowed and gives this result. -/
theorem pathStep1 : applyMoves 90 pathMoves1
    (drilledFacets, apex) = some (pathFacets1, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem pathStep2 : applyMoves 90 pathMoves2
    (pathFacets1, apex) = some (reducedFacets, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_reduced :
    IsPairHomeomorphic 90 reducedFacets apex drilledFacets apex :=
  (isPairHomeomorphic_of_applyMoves pathStep2).trans
    (isPairHomeomorphic_of_applyMoves pathStep1)

end VolumeConjecture.Expansion.SixTwo.Certificate
