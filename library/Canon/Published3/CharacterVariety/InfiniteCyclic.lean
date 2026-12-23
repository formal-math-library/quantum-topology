import Canon.AlgebraicSet.Curve
import Canon.Lemmas.Links3.CharacterVariety.InfiniteCyclicTraces

/-!
# The character variety of the infinite cyclic group

A representation of the infinite cyclic group in `SL₂(ℂ)` is a matrix `A`, the image of the
generator, and the traces of all powers of `A` are polynomials in the trace of `A`. So a character
is known from its value at the generator, which can be any complex number: the character variety of
the infinite cyclic group is the affine line, with the trace of the generator as coordinate.

## Main definitions

* `Published3.InfiniteCyclic.traceEquiv`: the bijection between the characters and `ℂ`.
* `Published3.InfiniteCyclic.coordinateRingEquiv`: the isomorphism of the ring of polynomials in
  one variable onto the coordinate ring of the set of characters.
* `Published3.InfiniteCyclic.characterCurve`: the set of all characters as an irreducible affine
  curve.
-/

namespace Published3.InfiniteCyclic

open CharacterVariety Polynomial

/-- The `SL₂(ℂ)`-character variety of the infinite cyclic group is the affine line: the bijection
from the set of characters to `ℂ` that sends a character to its value at the generator, which is
the trace of the matrix that represents the generator.

See more: abouzaid-manolescu-sheaf-theoretic-model p.10 -/
noncomputable def traceEquiv : characterSet (Multiplicative ℤ) ≃ ℂ :=
  .ofBijective (traceFunction (.ofAdd 1)) bijective_traceFunction

/-- The coordinate ring of the `SL₂(ℂ)`-character variety of the infinite cyclic group is the ring
of polynomials in one variable: the isomorphism that sends the variable to the trace function of
the generator.

See more: abouzaid-manolescu-sheaf-theoretic-model p.10 -/
noncomputable def coordinateRingEquiv : ℂ[X] ≃ₐ[ℂ] characterCoordinateRing (Multiplicative ℤ) :=
  .ofBijective (aeval ⟨traceFunction (.ofAdd 1), traceFunction_mem _⟩) bijective_aeval

/-- The `SL₂(ℂ)`-character variety of the infinite cyclic group as a curve: the set of all
characters, which is an irreducible affine curve.

See more: abouzaid-manolescu-sheaf-theoretic-model p.10 -/
noncomputable def characterCurve :
    AlgebraicSet.Curve (characterCoordinateRing (Multiplicative ℤ)) where
  carrier := Set.univ
  isClosed := @isClosed_univ _ (AlgebraicSet.zariskiTopology _)
  dim_eq_one := AlgebraicSet.dim_eq_one_of_infinite _ infinite_univ
    (AlgebraicSet.inter_zeroLocus_finite_of_ne_zero _ finite_zeroLocus)
    fun χ _ => isClosed_singleton χ
  isIrreducible := AlgebraicSet.isIrreducible_of_infinite _ infinite_univ
    (AlgebraicSet.inter_zeroLocus_finite_of_ne_zero _ finite_zeroLocus)
  finiteType := .of_surjective ((Ideal.Quotient.mkₐ ℂ _).comp (aeval ⟨_, traceFunction_mem _⟩))
    ((Ideal.Quotient.mkₐ_surjective ℂ _).comp bijective_aeval.surjective)
  existsUnique_eval φ _ := existsUnique_eval φ

end Published3.InfiniteCyclic
