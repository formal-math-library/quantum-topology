/-
The Kashaev values of the closures of the certified word of the knot 7₄.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ClosureValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Complement
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenFour.Sum

/-!
# The values of `7₄`

The word of the sum and the word of the certificates have codes joined by a checked chain of
Reidemeister moves.  The two words present the same knots.

## Main results

* `VolumeConjecture.Expansion.SevenFour.kashaevValue_of_isClosure`
-/

noncomputable section

open scoped Manifold
open Metric
open VolumeConjecture.Expansion.SignedWord

namespace VolumeConjecture.Expansion.SevenFour

/-- The chain from the code of the certified word to the code of the word of the sum. -/
def wordChain : List SignedWord.Move :=
    [.turn 17, .slide 0 2 8, .turn 11, .slide 8 3 4, .turn 0, .slide 4 8 5, .turn 5,
      .eraseLoop 6, .turn 0, .insertLoop 0 true false, .turn 1, .slide 7 0 1, .turn 0, .turn 12]

/-- The knots of the certified word are those of the word of the sum. -/
theorem isClosureKnot_sumWord {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsClosureKnot ⟨4, word⟩ K) : IsClosureKnot ⟨4, sumWord⟩ K :=
  isClosureKnot_of_chainEnd? (V := (closureWord word).turned 0)
    (V' := (closureWord sumWord).turned 0) (ms := wordChain)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hK

/-- **The values at the closures of the certified word.** -/
theorem kashaevValue_of_isClosure {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) {N : ℕ}
    (hN : 1 ≤ N) :
    kashaevValue L₀.toSphere N =
      ∑ k ∈ sumData.indices N, sumData.summand N k := by
  have : NeZero N := ⟨by omega⟩
  rw [kashaevValue_of_isClosureKnot (isClosureKnot_sumWord ⟨L₀, hw, .inl (.refl _)⟩) hN,
    stateSum_eq]

end VolumeConjecture.Expansion.SevenFour

end
