import Canon.RingTheory.WeylAlgebra.Quantum
import Mathlib.Algebra.Polynomial.Laurent

open QWeylAlgebra

noncomputable section

section Holonomic

variable {K : Type*} [Field K] {ι : Type*} [Finite ι] [DecidableEq ι]
  {M : Type*} [AddCommGroup M] [Module K M]

def IsQHolonomic (p : Kˣ) (f : (ι → ℕ) → M) : Prop :=
  homologicalDimension (annihilatorIdeal (actNat (q := p) M) f) ≤ (Nat.card ι : WithBot ℕ∞)

def IsQHolonomicInt (p : Kˣ) (f : (ι → ℤ) → M) : Prop :=
  homologicalDimension (annihilatorIdeal (actInt (q := p) M) f) ≤ (Nat.card ι : WithBot ℕ∞)

end Holonomic

section Symbol

@[ext]
structure QDifferenceOperator (R : Type*) [CommRing R] where
  coeffs : Polynomial (LaurentPolynomial R)

namespace QDifferenceOperator

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

def apply (q : Rˣ) (P : QDifferenceOperator R) (G : ℕ → M) : ℕ → M := fun n =>
  ∑ j ∈ Finset.range (P.coeffs.natDegree + 1),
    LaurentPolynomial.eval₂ (RingHom.id R) (q ^ n) (P.coeffs.coeff j) • G (n + j)

def toQTorusAlgebra (q : Rˣ) (P : QDifferenceOperator R) : QTorusAlgebra R q Unit :=
  let mk := RingQuot.mkAlgHom R (QTorusAlgebra.Rel R q Unit)
  let Qu : (QTorusAlgebra R q Unit)ˣ :=
    ⟨mk (FreeAlgebra.ι R (.inl (.inl ()))), mk (FreeAlgebra.ι R (.inr (.inl ()))),
      by rw [← map_mul, ← map_one mk]; exact RingQuot.mkAlgHom_rel R (.inv_right _),
      by rw [← map_mul, ← map_one mk]; exact RingQuot.mkAlgHom_rel R (.inv_left _)⟩
  let ev : LaurentPolynomial R →ₐ[R] QTorusAlgebra R q Unit :=
    AddMonoidAlgebra.lift R _ ℤ ((Units.coeHom _).comp (zpowersHom _ Qu))
  P.coeffs.sum fun j a => ev a * QWeylAlgebra.toQTorus (E ()) ^ j

def principalSymbol (P : QDifferenceOperator R) : LaurentPolynomial R := P.coeffs.leadingCoeff

end QDifferenceOperator

end Symbol
