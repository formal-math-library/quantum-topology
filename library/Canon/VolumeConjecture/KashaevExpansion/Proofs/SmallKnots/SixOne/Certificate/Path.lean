/-
The stellar moves and the coning off for the knot 6₁, checked cheaply in the kernel.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.DrilledData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.SixOne.Certificate.PathData
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.PathKernel

/-!
# Simplifying the coned-off complex: `6₁`

The data are those of `Canon.SixOne.Certificate`.  The stellar moves that reduce the coned-off
complex are checked in blocks, which takes a fraction of the time of the checks on lists.
-/

namespace VolumeConjecture.Expansion.SixOne.Certificate

open Canon.FacetComplex Canon.SixOne.Certificate

/-- Step 1 is allowed and gives this result. -/
theorem pathStep1 : applyMoves 192 pathMoves1
    (drilledFacets, apex) = some (pathFacets1, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 2 is allowed and gives this result. -/
theorem pathStep2 : applyMoves 192 pathMoves2
    (pathFacets1, apex) = some (pathFacets2, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 3 is allowed and gives this result. -/
theorem pathStep3 : applyMoves 192 pathMoves3
    (pathFacets2, apex) = some (pathFacets3, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 4 is allowed and gives this result. -/
theorem pathStep4 : applyMoves 192 pathMoves4
    (pathFacets3, apex) = some (pathFacets4, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- Step 5 is allowed and gives this result. -/
theorem pathStep5 : applyMoves 192 pathMoves5
    (pathFacets4, apex) = some (reducedFacets, apex) :=
  PathKernel.applyMoves_of_check (by decide +kernel)

/-- The steps together. -/
theorem isPairHomeomorphic_reduced :
    IsPairHomeomorphic 192 reducedFacets apex drilledFacets apex :=
  ((((isPairHomeomorphic_of_applyMoves pathStep5).trans
    (isPairHomeomorphic_of_applyMoves pathStep4)).trans
    (isPairHomeomorphic_of_applyMoves pathStep3)).trans
    (isPairHomeomorphic_of_applyMoves pathStep2)).trans
    (isPairHomeomorphic_of_applyMoves pathStep1)

end VolumeConjecture.Expansion.SixOne.Certificate
