/-
The shift of the spectral parameter on the ring of q-characters.
-/
import Canon.QuantumGroup.QuantumAffineQCharacter

/-!
# The shift of the spectral parameter

## Main definition

* `Published2.QCharacter.spectralShift I t`: the automorphism of the ring of q-characters that sends
  `Y_{i,a}` to `Y_{i,a t}`.
-/

noncomputable section

namespace Published2.QCharacter

open QuantumGroup.QuantumAffine

/-- The **shift of the spectral parameter** by `t`: the automorphism of the ring of q-characters
that sends `Y_{i,a}` to `Y_{i,a t}` for all `i` and `a`.  It takes the q-character of a module `V`
over the quantum affine algebra to the q-character of `V(t)`, the pull-back of `V` under the
automorphism `τ_t`.

See more: standard notion (Frenkel–Reshetikhin, The q-characters of representations of quantum affine algebras) -/
def spectralShift (I : Type*) (t : ℂˣ) : QCharacterRing I ≃+* QCharacterRing I :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ
    (Finsupp.domCongr ((Equiv.refl I).prodCongr (Equiv.mulRight t)))

end Published2.QCharacter
