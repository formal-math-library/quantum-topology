import Canon.SymmetricFunction.Schur
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# The involution on symmetric functions

The ring of symmetric functions in countably many variables is the polynomial ring on the complete
functions `h₁, h₂, …`, the variable with index `m` standing for `h_(m+1)`, and also the polynomial
ring on the elementary functions `e₁, e₂, …`. The standard involution exchanges the two sequences.

## Main definitions

* `Published2.SymmetricFunction.elementary R k`: the elementary symmetric function `e_k`.
* `Published2.SymmetricFunction.omega R`: the involution `ω`.
-/

noncomputable section

namespace Published2.SymmetricFunction

/-- The *elementary symmetric function* `e_k` in the ring `R[h₁, h₂, …]` of symmetric functions: the
Schur function of the column with `k` cells, which is the determinant of the matrix with the entry
`h_(1 - i + j)` in row `i` and column `j`, of size `k`.

See more: lukac-idempotents-hecke-algebra p.2 -/
def elementary (R : Type*) [CommRing R] (k : ℕ) : MvPolynomial ℕ R :=
  Matrix.det (Matrix.of fun i j : Fin k => SymmetricFunction.complete R (1 - (i : ℕ) + (j : ℕ)))

/-- The *standard involution* `ω` on the ring `R[h₁, h₂, …]` of symmetric functions, which exchanges
the elementary and the complete functions: the homomorphism of `R`-algebras that sends `h_k` to
`e_k` for every `k ≥ 1`. It then sends `e_k` to `h_k`.

See more: maulik-stable-pairs-homfly p.17 -/
def omega (R : Type*) [CommRing R] : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R :=
  MvPolynomial.aeval fun m => elementary R (m + 1)

end Published2.SymmetricFunction

end
