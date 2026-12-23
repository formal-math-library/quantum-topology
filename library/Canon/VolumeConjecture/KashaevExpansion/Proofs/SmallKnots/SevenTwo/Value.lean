/-
The Kashaev values of the closures of the certified word of the knot 7₂.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.Cases
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ClosureValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Complement
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SevenTwo.Sum

/-!
# The values of `7₂`

The word of the sum and the word of the certificates have codes joined by a checked chain of
Reidemeister moves.  The word of the certificates has all crossings negative, so its values are
conjugates.

## Main results

* `VolumeConjecture.Expansion.SevenTwo.kashaevValue_of_isClosure`
-/

noncomputable section

open scoped Manifold
open Metric
open ComplexConjugate
open Finset
open Canon (qPochhammer)
open Canon.MelvinMorton (gaussian)
open Canon.QuantumDilog (root)
open VolumeConjecture.Expansion.SignedWord

namespace VolumeConjecture.Expansion.SevenTwo

/-- The chain from the code of the certified word to the code of the word of the sum. -/
def wordChain : List SignedWord.Move :=
    [.turn 17, .slide 6 5 8, .turn 0, .slide 6 5 7, .turn 0, .eraseLoop 6, .turn 0,
      .insertLoop 2 false true, .turn 2, .slide 1 0 7, .turn 16, .slide 4 0 1, .turn 0,
      .eraseBigon 1 2, .turn 0, .insertBigon 1 13 false false, .turn 12, .slide 7 1 0, .turn 0,
      .slide 8 1 0, .turn 0, .eraseLoop 0, .turn 13, .insertLoop 7 false false, .turn 7,
      .slide 1 0 7, .turn 10, .slide 6 0 1, .turn 4, .turn 14]

/-- The knots of the certified word are those of the word of the sum. -/
theorem isClosureKnot_sumWord {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : IsClosureKnot ⟨4, word.map fun x => (x.1, !x.2)⟩ K) :
    IsClosureKnot ⟨4, sumWord⟩ K :=
  isClosureKnot_of_chainEnd? (V := (closureWord (word.map fun x => (x.1, !x.2))).turned 0)
    (V' := (closureWord sumWord).turned 0) (ms := wordChain)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hK

/-- **The values at the closures of the certified word.** -/
theorem kashaevValue_of_isClosure {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) {N : ℕ}
    (hN : 1 ≤ N) :
    kashaevValue L₀.toSphere N =
      conj (∑ n ∈ range N, root N ^ n * qPochhammer (root N) n ^ 2 *
        ∑ s ∈ range (n + 1), gaussian (root N) n s * root N ^ (s ^ 2 + s) *
          twistSum (root N) s) := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨L₁, h₁, h₂⟩ : ∃ L₁, Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk
      (word.map fun x => (x.1, !x.2)))) L₁ ∧ L₁.mirror = L₀ :=
    ⟨L₀.mirror, isClosure_mirror (by
      simpa [List.map_map, Function.comp_def] using hw), Knot.Link.mirror_mirror L₀⟩
  rw [← h₂, kashaevValue_mirror,
    kashaevValue_of_isClosureKnot (isClosureKnot_sumWord ⟨L₁, h₁, .inl (.refl _)⟩) hN,
    stateSum_eq]

end VolumeConjecture.Expansion.SevenTwo

end
