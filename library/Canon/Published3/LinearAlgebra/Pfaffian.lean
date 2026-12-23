import Mathlib.Algebra.Algebra.Rat
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The Pfaffian of a matrix

The Pfaffian of a skew-symmetric matrix of even size is a square root of its determinant that is a
polynomial in the entries.

## Main definition

* `Published3.pfaffian`: the Pfaffian.
-/

namespace Published3

open Equiv

variable {R : Type*} [CommRing R] [Algebra ℚ R] {N : ℕ}

/-- The **Pfaffian** of a skew-symmetric matrix `A` of size `2 N`: the sum of the products
`A (τ 1) (τ 2) * ⋯ * A (τ (2 N - 1)) (τ (2 N))` over the permutations `τ` of the indices
`1, …, 2 N`, each with the sign of `τ`, divided by `2 ^ N * N!`.

See more: kitaev-anyons p.57
Convention: here the indices begin with `0`. The formula makes sense for every matrix `A`, and gives then the Pfaffian of the skew-symmetric matrix `(A - Aᵀ) / 2`. -/
def pfaffian (A : Matrix (Fin (2 * N)) (Fin (2 * N)) R) : R :=
  (2 ^ N * N.factorial : ℚ)⁻¹ • ∑ τ : Perm (Fin (2 * N)),
    Perm.sign τ • ∏ k : Fin N, A (τ ⟨2 * k, by omega⟩) (τ ⟨2 * k + 1, by omega⟩)

end Published3
