/-
Torsion coefficients of an Alexander polynomial.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Torsion coefficients

The torsion coefficients of a knot are the Milnor–Turaev torsion of its zero surgery. They are read
off the coefficients of the Alexander polynomial, and Ozsváth and Szabó compare them with the
correction terms of the lens spaces that are surgeries on the knot.

## Main definitions

* `Published2.LensSpaceCorrection.torsionCoefficient Δ i`: the torsion coefficient `t_i`.
-/

open scoped LaurentPolynomial

noncomputable section

namespace Published2.LensSpaceCorrection

/-- The **torsion coefficient** `t_i`: the sum of `j * a (|i| + j)` over the positive integers `j`,
where `a x` is the coefficient of `T ^ x` in the Laurent polynomial `Δ`. When `Δ` is the
symmetrised Alexander polynomial of a knot `K`, it is the torsion coefficient `t_i(K)`.

See more: ozsvath-szabo-knot-floer-rational-surgeries p.11 ; ozsvath-szabo-absolutely-graded-floer p.8 -/
def torsionCoefficient (Δ : ℤ[T;T⁻¹]) (i : ℤ) : ℤ :=
  ∑ᶠ j : ℕ, j * Δ.coeff (|i| + j)

end Published2.LensSpaceCorrection

end
