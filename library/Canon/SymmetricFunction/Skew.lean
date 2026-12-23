/-
Skew Schur functions.
-/
import Canon.SymmetricFunction.Schur

/-!
# Skew Schur functions

The skew Schur function of two Young diagrams `η ⊆ μ` is given by the skew determinant of Jacobi
and Trudi.

## Main definitions

* `SymmetricFunction.skewSchur R μ η`: the function `s_(μ/η)`.
-/

noncomputable section

namespace SymmetricFunction

open Classical in
/-- The skew Schur function `s_(μ/η)` in the ring `R[h₁, h₂, …]` of symmetric functions: for
`η ⊆ μ` the determinant with entry `h_(μ_i - η_j - i + j)` in row `i` and column `j`, of size the
number of rows of `μ`, and `0` when `η` is not contained in `μ`.

See more: lllz-mathematical-theory-topological p.10
See more: standard textbooks
Convention: the skew determinant of Jacobi and Trudi is the definition; the variable of index m is h_(m+1), as for the Schur function; rows are numbered from 0. -/
def skewSchur (R : Type*) [CommRing R] (μ η : YoungDiagram) : MvPolynomial ℕ R :=
  if η ≤ μ then
    Matrix.det (Matrix.of fun i j : Fin (μ.colLen 0) =>
      complete R ((μ.rowLen i : ℤ) - η.rowLen j - (i : ℕ) + (j : ℕ)))
  else 0

end SymmetricFunction
