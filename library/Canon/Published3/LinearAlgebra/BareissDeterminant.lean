/-
The determinant by fraction-free elimination.
-/
import Canon.Published3.LinearAlgebra.BareissRound
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Basic

/-!
# The determinant by fraction-free elimination

Bareiss's elimination computes the determinant of a matrix of integers without fractions. Each round
looks for a pivot in the first column, brings it to the corner by an exchange of two rows, and
leaves a matrix of one row and one column less. The pivot of the last round is the determinant, up
to the sign of the exchanges.

## Main definition

* `Published3.bareissDet A`: the determinant of `A` found by elimination.
-/

namespace Published3

variable {R : Type*} [EuclideanDomain R] [DecidableEq R]

/-- The rounds of the elimination on the square matrix `A`, when `p` was the pivot of the round
before. The pivot is the first entry of the first column that is not zero; its row is exchanged with
the first row, at the price of a sign. The result is zero when the column has no such entry, and the
last pivot `p` when nothing of the matrix is left. -/
def bareissPivot : (n : ℕ) → R → Matrix (Fin n) (Fin n) R → R
  | 0, p, _ => p
  | n + 1, p, A =>
    match (List.finRange (n + 1)).find? fun i => A i 0 ≠ 0 with
    | none => 0
    | some i => (if i = 0 then 1 else -1) *
        bareissPivot n (A i 0) (bareissRound p (A.submatrix (Equiv.swap 0 i) id))

/-- The **determinant by fraction-free elimination**: what Bareiss's elimination, with exchanges of
rows where a pivot is missing, makes of the square matrix `A`. It starts with `1` as the pivot
before the first round.

See more: standard notion (E. H. Bareiss, Sylvester's identity and multistep integer-preserving Gaussian elimination, 1968)
Convention: the pivot is the first entry of the column that is not zero; the entries lie in a Euclidean domain, such as `ℤ`. -/
def bareissDet {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : R :=
  bareissPivot n 1 A

end Published3
