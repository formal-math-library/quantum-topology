/-
The Kashaev values of the closures of the word of the knot 6₁.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.ClosureValue
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.Complement
import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.SixOne.StateSum

/-!
# The values of the closures of the word of `6₁`

The value at `T = exp (-2πi/(4N))` of a knot that is a closure of the word is the conjugate of the
double sum of `6₁`, and that of a closure of the mirrored word is the double sum.

## Main results

* `VolumeConjecture.Expansion.SixOne.kashaevValue_of_isClosure`
* `VolumeConjecture.Expansion.SixOne.kashaevValue_of_isClosure_mirrorWord`
-/

noncomputable section

open scoped Manifold Real ComplexConjugate
open LaurentPolynomial

open Canon.SixOne (word kashaevSum)

namespace VolumeConjecture.Expansion.SixOne

/-- The value of a closure of the word is the conjugate of the double sum. -/
theorem kashaevValue_of_isClosure {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk word)) L₀) {N : ℕ} (hN : 1 ≤ N) :
    kashaevValue L₀.toSphere N = conj (kashaevSum N) := by
  have : NeZero N := ⟨by omega⟩
  rw [kashaevValue_of_isClosureKnot (n := 3) (w := word) ⟨L₀, hw, .inl (.refl _)⟩ hN, stateSum_eq]

/-- The value of a closure of the mirrored word is the double sum. -/
theorem kashaevValue_of_isClosure_mirrorWord {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hw : Braid.IsClosure (Braid.BraidGroup.mk 4 (FreeGroup.mk mirrorWord)) L₀) {N : ℕ}
    (hN : 1 ≤ N) :
    kashaevValue L₀.toSphere N = kashaevSum N := by
  rw [← Knot.Link.mirror_mirror L₀, kashaevValue_mirror,
    kashaevValue_of_isClosure (isClosure_word hw) hN, Complex.conj_conj]

end VolumeConjecture.Expansion.SixOne

end
