/-
Compound matrices.
-/
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.PowersetCard
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Compound matrices

The `k`-th compound of a matrix is the matrix of its minors of size `k`.  All compounds together
form one matrix, indexed by the sets of rows and the sets of columns: the matrix of the map that `A`
induces on the exterior algebra.

## Main definitions

* `Published2.CompoundMatrix.compound k A`: the `k`-th compound matrix of `A`.
* `Published2.CompoundMatrix.directSum A`: the direct sum of all compound matrices of `A`.
-/

namespace Published2.CompoundMatrix

variable {m n R : Type*} [LinearOrder m] [LinearOrder n] [CommRing R]

/-- The `k`-th **compound matrix** of a matrix `A`: its rows are indexed by the sets of `k` rows of
`A` and its columns by the sets of `k` columns, and the entry at `s` and `t` is the minor of `A` on
the rows in `s` and the columns in `t`, both taken in increasing order.

Original citation: Horn, Johnson, Matrix Analysis.
See more: standard notion (Bar-Shalom and Margaliot, Compound matrices in systems and control theory,
arXiv:2103.15097, Definition 1) -/
def compound (k : ℕ) (A : Matrix m n R) : Matrix (Set.powersetCard m k) (Set.powersetCard n k) R :=
  Matrix.of fun s t => (A.submatrix (s.1.orderEmbOfFin s.2) (t.1.orderEmbOfFin t.2)).det

/-- The direct sum of all **compound matrices** of a matrix `A`.  Its rows and columns are indexed
by the finite sets of rows and of columns of `A`, in other words by the states that mark some rows,
or some columns, as occupied.  The entry at `s` and `t` is the minor of `A` on the rows in `s` and
the columns in `t` when there are as many of the one as of the other, and `0` otherwise.  It is the
matrix of the map that `A` induces on the exterior algebra.

Original citation: Horn, Johnson, Matrix Analysis.
See more: standard notion (Bar-Shalom and Margaliot, Compound matrices in systems and control theory,
arXiv:2103.15097, Definition 1) -/
def directSum (A : Matrix m n R) : Matrix (Finset m) (Finset n) R :=
  Matrix.of fun s t => if h : s.card = t.card then compound t.card A ⟨s, h⟩ ⟨t, rfl⟩ else 0

end Published2.CompoundMatrix
