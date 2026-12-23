import Canon.QHolonomic.QWeylAlgebra
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The `q`-Weyl algebra `A_r` over `ℤ[q, q⁻¹]`

The `q`-Weyl algebra of `r` variables of the theory of `q`-holonomic functions is an algebra over
the ring `ℤ[q, q⁻¹]` of Laurent polynomials in an indeterminate `q`: it has the generators
`Q_1, …, Q_r`, `E_1, …, E_r`, which stand for the multiplication and shift operators on discrete
functions of `r` variables, and the relations that these operators satisfy.

* `QHolonomic.LaurentQWeylAlgebra r`: the `q`-Weyl algebra `A_r`, as the `q`-Weyl algebra of
  `QHolonomic.QWeylAlgebra` over `ℤ[T;T⁻¹]` with parameter the variable `T`, on `r` variables.
* `QHolonomic.LaurentQWeylAlgebra.Q`, `QHolonomic.LaurentQWeylAlgebra.E`: its generators.
-/

noncomputable section

namespace QHolonomic

open LaurentPolynomial

/-- The `q`-Weyl algebra `A_r` of `r` variables, for an indeterminate `q`: the algebra over the
ring `ℤ[q, q⁻¹]` of Laurent polynomials with integer coefficients on the `2 r` generators
`Q_1, …, Q_r`, `E_1, …, E_r` with the relations `Q_i Q_j = Q_j Q_i`, `E_i E_j = E_j E_i`,
`Q_i E_j = E_j Q_i` for `i ≠ j`, and `E_i Q_i = q Q_i E_i`; that is, the free associative algebra
on these letters divided by the two-sided ideal of these relations.

See more: garoufalidis-le-q-holonomic p.6
Convention: `ℤ[q, q⁻¹]` is `ℤ[T;T⁻¹]`, with the variable `T` for `q`; the variables are indexed by `Fin r`; for `r = 0` the algebra is `ℤ[q, q⁻¹]` itself. -/
def LaurentQWeylAlgebra (r : ℕ) : Type :=
  QWeylAlgebra ℤ[T;T⁻¹] (T 1) (Fin r)
deriving Ring, Algebra ℤ[T;T⁻¹]

namespace LaurentQWeylAlgebra

/-- The generator `Q_i` of the `q`-Weyl algebra `A_r`. -/
def Q {r : ℕ} (i : Fin r) : LaurentQWeylAlgebra r :=
  QWeylAlgebra.Q _ i

/-- The generator `E_i` of the `q`-Weyl algebra `A_r`. -/
def E {r : ℕ} (i : Fin r) : LaurentQWeylAlgebra r :=
  QWeylAlgebra.E _ i

end LaurentQWeylAlgebra

end QHolonomic

end
