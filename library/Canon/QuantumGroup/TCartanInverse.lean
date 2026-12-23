/-
The inverse of the T-Cartan matrix of a Cartan datum.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Fintype.BigOperators

/-!
# The inverse of the `T`-Cartan matrix

The symmetrised Cartan matrix `b_{ij} = d_i a_{ij}` of finite type has a `T`-deformation
`B(T) = ([b_{ij}]_T)`, whose inverse has the form `C(T) / [l]_T` with `C(T)` a matrix of Laurent
polynomials.

## Main definitions

* `QuantumGroup.CartanDatum.IsTCartanInverse C l c`: `B(T)⁻¹ = c(T) / [l]_T`.
-/

noncomputable section

open LaurentPolynomial

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The pair of a positive integer `l` and a matrix `c` of Laurent polynomials inverts the
`T`-Cartan matrix `B(T) = ([d_i a_{ij}]_T)`: `c B(T) = [l]_T`, written with both sides times
`T - T⁻¹`.

See more: gautam-toledano-laredo-meromorphic-tensor-equivalence p.23
Convention: any such pair is allowed; the source takes one with nonnegative coefficients, `l` a multiple of the dual Coxeter number. -/
def IsTCartanInverse (C : CartanDatum I) (l : ℕ) (c : I → I → LaurentPolynomial ℤ) : Prop :=
  0 < l ∧ ∀ i k, ∑ j, c i j * (T (C.pairing j k) - T (-C.pairing j k)) =
    if i = k then T (l : ℤ) - T (-(l : ℤ)) else 0

end QuantumGroup.CartanDatum

end
