/-
The determinant and the quadratic form modulo 2 of a Seifert matrix.
-/
import Canon.Knot.Determinant
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The determinant and the quadratic form modulo two of a Seifert matrix

Two invariants of a knot or link are read off a Seifert matrix `V` by way of the symmetric matrix
`V + Vᵀ`: the determinant is the absolute value of its determinant, and the Arf invariant is that of
a quadratic form over `ℤ/2` with this matrix as its polar form.

## Main definitions

* `Published3.seifertDeterminant V`: the number `|det (V + Vᵀ)|`.
* `Published3.seifertModTwoForm V`: the quadratic form `x ↦ x V xᵀ` over `ℤ/2`.
-/

namespace Published3

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **determinant of a Seifert matrix** `V`: the absolute value of `det (V + Vᵀ)`.  If `V` is a
Seifert matrix of a link, this number is the determinant of the link.

See more: standard textbooks -/
def seifertDeterminant (V : Matrix ι ι ℤ) : ℕ := Knot.IsDeterminant.seifertMatrixDeterminant V

/-- The **quadratic form modulo two of a Seifert matrix** `V` of size `n`: the form `q` on
`(ℤ/2) ^ n` with `q x = x V xᵀ`, the entries of `V` being reduced modulo two.  If `V` is a Seifert
matrix of a knot, the Arf invariant of `q` is the Arf invariant of the knot.

See more: livingston-survey-knot-concordance p.7
Convention: the source takes the matrix of a knot, of size `2 g`; here it may be any square integer matrix, and the polar form `V + Vᵀ` may be singular, as for links. -/
def seifertModTwoForm (V : Matrix ι ι ℤ) : QuadraticForm (ZMod 2) (ι → ZMod 2) :=
  (V.map (Int.cast : ℤ → ZMod 2)).toQuadraticForm'

end Published3
