/-
The matrices of the sutured annular Khovanov differential.
-/
import Canon.Khovanov.AnnularComplex

/-!
# The matrices of the annular differential

The sutured annular Khovanov differential preserves the annular degree. So it is a matrix of
integers for every degree, whose rows and columns are the generators of this degree.

## Main definitions

* `Published2.AnnularKhovanov.annularMatrix A k`: the matrix in annular degree `k`.
-/

open Diagram KhovanovB

namespace Published2.AnnularKhovanov

/-- The **matrix of the sutured annular differential** in annular degree `k`: its rows and columns
are the generators of degree `k` of the Khovanov complex of the annular diagram `A`, and the row of
a generator `x` has the integer coefficients of `∂₀ x`.

See more: grigsby-ni-sutured-khovanov-homology p.3 ; glw-annular-khovanov-homology p.8
Convention: a matrix acts on rows of coefficients from the right. -/
def annularMatrix (A : AnnularPD) (k : ℤ) : Matrix {x : EnhancedState A.toPD // kDegree A x = k}
    {x : EnhancedState A.toPD // kDegree A x = k} ℤ :=
  Matrix.of fun x y => annularDifferential ℤ A (Pi.single x.1 1) y.1

end Published2.AnnularKhovanov
