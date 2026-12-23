/-
Schur functions in the ring of symmetric functions, by the determinant of Jacobi and Trudi.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Schur functions

The ring of symmetric functions in countably many variables is the polynomial ring on the complete
homogeneous symmetric functions `h₁, h₂, …`; the variable with index `m` stands for `h_(m+1)`.

## Main definitions

* `SymmetricFunction.complete R k`: the function `h_k`, for an integer `k`.
* `SymmetricFunction.schur R μ`: the Schur function of a Young diagram.
-/

noncomputable section

namespace SymmetricFunction

open MvPolynomial

/-- The complete homogeneous symmetric function `h_k` in the ring `R[h₁, h₂, …]` of symmetric
functions over `R`, the variable with index `m` standing for `h_(m+1)`: it is `1` for `k = 0` and
`0` for `k < 0`.

See more: lukac-idempotents-hecke-algebra p.2
See more: standard textbooks
Convention: symmetric functions are taken as polynomials in h₁, h₂, …, by the fundamental theorem; h₀ = 1 and h_k = 0 for k < 0. -/
def complete (R : Type*) [CommRing R] (k : ℤ) : MvPolynomial ℕ R :=
  if k < 0 then 0 else if k = 0 then 1 else X (k.toNat - 1)

/-- The Schur function `s_μ` of a Young diagram in the ring of symmetric functions: the
determinant of the matrix with the entry `h_(μ_i - i + j)` in row `i` and column `j`, of size the
number of rows of `μ`. Its value in finitely many variables is the quotient of alternants.

See more: lukac-idempotents-hecke-algebra p.2
See more: standard textbooks
Convention: Jacobi–Trudi is taken as the definition, the source's being the inverse limit of the quotients of alternants; rows are numbered from 0. -/
def schur (R : Type*) [CommRing R] (μ : YoungDiagram) : MvPolynomial ℕ R :=
  Matrix.det (Matrix.of fun i j : Fin (μ.colLen 0) =>
    complete R ((μ.rowLen i : ℤ) - (i : ℕ) + (j : ℕ)))

end SymmetricFunction
