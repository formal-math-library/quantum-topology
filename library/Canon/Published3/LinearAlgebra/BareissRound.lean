/-
One round of Bareiss's fraction-free elimination.
-/
import Mathlib.Algebra.EuclideanDomain.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Fraction-free elimination

Bareiss's elimination brings a matrix of integers to triangular form without leaving the integers. A
round uses the corner entry of the matrix that is left as its pivot, replaces every entry outside
the first row and the first column by a determinant of size two, and divides by the pivot of the
round before. The division leaves no remainder, because the entries after `k` rounds are minors of
size `k + 1` of the matrix at the start; the last entry is its determinant.

## Main definition

* `Published3.bareissRound p A`: the matrix that a round with previous pivot `p` makes out of `A`.
-/

namespace Published3

/-- One round of Bareiss's fraction-free elimination, on the matrix `A` that is left to eliminate:
its corner entry `A₀₀` is the pivot of the round and `p` is the pivot of the round before, which is
`1` for the first round. The result has one row and one column less than `A`, and its entries are

`(A₀₀ Aᵢⱼ - Aᵢ₀ A₀ⱼ) / p` for `i, j ≥ 1`.

See more: standard notion (E. H. Bareiss, Sylvester's identity and multistep integer-preserving Gaussian elimination, 1968)
Convention: the entries lie in a Euclidean domain, such as `ℤ` or a field; a division that leaves a remainder, which the elimination never meets, gives the Euclidean quotient. -/
def bareissRound {R : Type*} [EuclideanDomain R] {m n : ℕ} (p : R)
    (A : Matrix (Fin (m + 1)) (Fin (n + 1)) R) : Matrix (Fin m) (Fin n) R :=
  Matrix.of fun i j => (A 0 0 * A i.succ j.succ - A i.succ 0 * A 0 j.succ) / p

end Published3
