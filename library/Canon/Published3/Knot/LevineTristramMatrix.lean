import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The Levine–Tristram matrix over the Laurent polynomials

A Seifert matrix `V` of a link gives a hermitian matrix `(1 - z) V + (1 - conj z) Vᵀ` for every
complex number `z` of modulus one. Its signature is the Levine–Tristram signature of the link. With
a variable `T` for `z` and `T⁻¹` for its conjugate, these matrices become one matrix over the
Laurent polynomials.

## Main definition

* `Published3.levineTristramMatrix V`: the matrix `(1 - T) V + (1 - T⁻¹) Vᵀ`.
-/

open LaurentPolynomial

namespace Published3

/-- The **Levine–Tristram matrix** `(1 - T) V + (1 - T⁻¹) Vᵀ` of a square integer matrix `V`, over
the Laurent polynomials in `T`. It is hermitian for the involution that exchanges `T` and `T⁻¹`. If
`V` is a Seifert matrix of a link and `T` is replaced by a complex number of modulus one, its
signature is the Levine–Tristram signature of the link.

See more: borodzik-zarzycki-real-seifert-forms p.9
Convention: a variable takes the place of the complex number of the source; `V` is any square integer matrix. -/
noncomputable def levineTristramMatrix {ι : Type*} (V : Matrix ι ι ℤ) : Matrix ι ι ℤ[T;T⁻¹] :=
  (1 - T 1 : ℤ[T;T⁻¹]) • V.map C + (1 - T (-1) : ℤ[T;T⁻¹]) • V.transpose.map C

end Published3
