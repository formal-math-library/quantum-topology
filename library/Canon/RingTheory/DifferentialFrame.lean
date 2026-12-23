import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.Derivation.Basic

/-!
# Rings of differential operators with a frame

A differential frame of a ring `D` over a commutative ring `R` is a ring map `R → D`, derivations
of `R` and pairwise commuting elements of `D` lifting them, such that `D` is free as a left
`R`-module on the monomials in these elements.  The ring of differential operators of a smooth
algebra in characteristic zero has such a frame wherever there are coordinates; so has the Weyl
algebra.

## Main definitions

* `DifferentialFrame`: a frame of a ring over a commutative ring.

## See more

* [K. Goodearl, R. Warfield, *An introduction to noncommutative Noetherian rings*, chapter 2]
-/

noncomputable section

open MvPolynomial

universe u v

namespace DifferentialFrame

variable {R : Type u} {D : Type v} [CommRing R] [Ring D] {n : ℕ}

/-- Evaluation of integral polynomials at pairwise commuting elements of a ring. -/
def evalCommuting (op : Fin n → D) (h : ∀ i j, Commute (op i) (op j)) :
    MvPolynomial (Fin n) ℤ →ₐ[ℤ] D :=
  haveI := Algebra.isMulCommutative_adjoin ℤ (s := Set.range op)
    (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact h i j)
  open scoped IsMulCommutative in
  (Algebra.adjoin ℤ (Set.range op)).val.comp
    (aeval fun i => ⟨op i, Algebra.subset_adjoin ⟨i, rfl⟩⟩)

/-- The monomials in pairwise commuting elements, as a monoid homomorphism. -/
def monomialHom (op : Fin n → D) (h : ∀ i j, Commute (op i) (op j)) :
    Multiplicative (Fin n →₀ ℕ) →* D :=
  (evalCommuting op h).toMonoidHom.comp (monomialOneHom ℤ (Fin n))

/-- The normally ordered operator of a polynomial: coefficients to the left of the monomials. -/
def normalFormHom (coeff : R →+* D) (op : Fin n → D) (h : ∀ i j, Commute (op i) (op j)) :
    MvPolynomial (Fin n) R →+ D :=
  AddMonoidAlgebra.liftNC (coeff : R →+ D) (monomialHom op h)

end DifferentialFrame

/-- Commuting derivations of `R`, lifted to commuting elements of a ring `D` over `R`, such that
`D` is free as a left `R`-module on the monomials in these lifts. -/
structure DifferentialFrame (R : Type u) (D : Type v) [CommRing R] [Ring D] (n : ℕ) where
  /-- Functions as operators of order zero. -/
  coeff : R →+* D
  /-- The derivations of the frame. -/
  der : Fin n → Derivation ℤ R R
  /-- The derivations as elements of `D`. -/
  op : Fin n → D
  op_commute : ∀ i j, Commute (op i) (op j)
  op_coeff : ∀ i f, op i * coeff f = coeff f * op i + coeff (der i f)
  normalForm_bijective :
    Function.Bijective (DifferentialFrame.normalFormHom coeff op op_commute)

end
