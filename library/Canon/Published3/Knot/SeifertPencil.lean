import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Data.Matrix.Basic

/-!
# The two Laurent polynomial matrices of a Seifert matrix

Let `V` be a Seifert matrix of a knot and `Λ = ℤ[T;T⁻¹]`.  The columns of the matrix `T V - Vᵀ` are
the relations of the Alexander module of the knot, and the Blanchfield pairing is given by the
inverse of the matrix `V - T Vᵀ`.  The two matrices are not the same: each is the negative of the
transpose of the other, and the pairing is well defined on the module just because of this.

## Main definitions

* `Published3.alexanderMatrix V`: the matrix `T V - Vᵀ` over `Λ`.
* `Published3.seifertPencil F V`: the matrix `V - T Vᵀ` over a field `F` that contains `Λ`.
-/

open LaurentPolynomial

namespace Published3

variable {ι : Type*}

/-- The **Alexander matrix** `T V - Vᵀ` of the square integer matrix `V`, with entries in the
Laurent polynomials `ℤ[T;T⁻¹]`.  It is the matrix `t A - Aᵀ` by which the cited formula presents the
Alexander module of a knot with the Seifert matrix `A`: this module is the quotient of the column
vectors by the columns of the matrix.  The whole module is `Matrix.seifertModule V`.

See more: friedl-powell-calculation-blanchfield-pairings p.4
See more: borodzik-zarzycki-real-seifert-forms p.10
Convention: defined for every square integer matrix; relations are columns; `T` is the variable t. -/
noncomputable def alexanderMatrix (V : Matrix ι ι ℤ) : Matrix ι ι ℤ[T;T⁻¹] :=
  (T 1 : ℤ[T;T⁻¹]) • V.map C - V.transpose.map C

/-- The matrix `V - T Vᵀ` of the square integer matrix `V`, with entries in a field `F` that
contains the Laurent polynomials `ℤ[T;T⁻¹]`.  It is the matrix `A - t Aᵀ` in the cited formula for
the Blanchfield pairing of a knot with the Seifert matrix `A`: over the field of rational functions
the pairing sends the classes of two vectors `v` and `w` to `vᵀ (T - 1) (V - T Vᵀ)⁻¹ w̄`.  The whole
pairing is `Matrix.blanchfieldValue V v w`.

See more: friedl-powell-calculation-blanchfield-pairings p.4
See more: borodzik-zarzycki-real-seifert-forms p.10
Convention: the source's field is that of the rational functions; here `F` is any commutative ring that is an algebra over the Laurent polynomials, so also these themselves; defined for every square integer matrix. -/
noncomputable def seifertPencil (F : Type*) [CommRing F] [Algebra ℤ[T;T⁻¹] F] (V : Matrix ι ι ℤ) :
    Matrix ι ι F :=
  (V.map C - (T 1 : ℤ[T;T⁻¹]) • V.transpose.map C).map (algebraMap ℤ[T;T⁻¹] F)

end Published3
