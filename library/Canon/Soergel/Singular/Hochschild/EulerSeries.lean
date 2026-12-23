import Canon.StatementNotions.WebsterWilliamson.Adic.WeightFiltration
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.LaurentSeries

/-!
# The Euler characteristic of the chromatographic spectral sequence

## Main definitions

* `WebsterWilliamson.Adic.PureFiltration.IsEulerSeries W χ`: the series `χ` is the Euler
  characteristic of the second page of the chromatographic spectral sequence.
-/

namespace WebsterWilliamson.Adic.PureFiltration

variable {Fq : Type} [Field Fq] [Fintype Fq] {S : QuotientStack Fq} [S.IsAlgebraic] {F : Type}
  [Field F] [Algebra Fq F] [IsAlgClosure Fq F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : Fq)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K : RationalComplex S F E} (W : PureFiltration K)

/-- The Laurent series `χ` in `q`, over the Laurent polynomials in `t`, is the Euler characteristic
of the second page of the chromatographic spectral sequence: all parts of the page have finite
dimension, for each `j` only finitely many are not zero, for small `j` all are zero, and `χ` is the
sum of `(-1) ^ l q ^ j t ^ k` times the dimension of the part with the indices `j`, `k` and `l`. For
the sheaf of a link diagram this is `Eul(L)`.

See more: webster-williamson-geometric-construction-colored p.26
See more: webster-williamson-geometric-construction-colored p.16 -/
def IsEulerSeries (χ : LaurentSeries (LaurentPolynomial ℤ)) : Prop :=
  (∀ j k l, Module.Finite (AlgebraicClosure ℚ_[ℓ]) (W.page 2 j k l)) ∧
    (∀ j, {p : ℤ × ℤ | Nontrivial (W.page 2 j p.1 p.2)}.Finite) ∧
    (∃ j₀ : ℤ, ∀ j < j₀, ∀ k l, Subsingleton (W.page 2 j k l)) ∧
    ∀ j, χ.coeff j = ∑ᶠ p : ℤ × ℤ,
      (p.2.negOnePow * Module.finrank (AlgebraicClosure ℚ_[ℓ]) (W.page 2 j p.1 p.2) : ℤ) •
        LaurentPolynomial.T p.1

end WebsterWilliamson.Adic.PureFiltration
