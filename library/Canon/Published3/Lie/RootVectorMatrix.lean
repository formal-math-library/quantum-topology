/-
Root vectors of the classical Lie algebras.
-/
import Canon.Hopf.FRT.Classical.Datum
import Mathlib.Data.Matrix.Basis

/-!
# Root vectors of the classical Lie algebras

The classical Lie algebras have the diagonal matrices as a Cartan subalgebra.  In `sl n` the root
vectors are matrix units.  In the orthogonal and symplectic Lie algebras, of a form that pairs each
basis vector with one opposite basis vector, most of them are sums or differences of two matrix
units: the second exchanges the row and the column of the first and takes the opposite places.

## Main definitions

* `Published3.rootVectorMatrix R S n a b`: the root vector with the matrix unit `E a b`.
-/

namespace Published3

/-- The place opposite to the place `a` in the vector representation of `so (2 n)`, `so (2 n + 1)`
or `sp (2 n)`: the places `i` and `n + i` are opposite to each other, for `i < n`, and the last
place of `so (2 n + 1)` is opposite to itself. -/
def oppositePlace (n a : ℕ) : ℕ :=
  if a < n then n + a else if a < 2 * n then a - n else a

/-- The **root vector** of the classical Lie algebra `sl n`, `so (2 n + 1)`, `sp (2 n)` or
`so (2 n)` of the series `S` at the places `a` and `b`, a matrix with entry `1` there.  Write `c'`
for the place opposite to `c`.  In the orthogonal Lie algebras it is `E a b - E b' a'`.  In the
symplectic one it is `E a b - E b' a'` if `a` and `b` lie in the same half of the basis,
`E a b + E b' a'` if they do not, and the matrix unit `E a b` for `b = a'`, at the long roots.  In
`sl n` it is `E a b`.

Convention: places are counted from 0; the root is `μ a - μ b`, with weights `μ i = e i`, `μ (n + i) = -e i` and `μ (2 n) = 0`. For `a = b`, and for `b = a'` in the orthogonal series, there is no such root, and the matrix is diagonal or zero.

See more: kirillov-jr-lie-groups-lie-algebras p.124
See more: kirillov-jr-lie-groups-lie-algebras p.125
See more: kirillov-jr-lie-groups-lie-algebras p.127
See more: kirillov-jr-lie-groups-lie-algebras p.128 -/
def rootVectorMatrix (R : Type*) [Ring R] (S : ClassicalSeries) (n : ℕ) (a b : Fin (S.dim n)) :
    Matrix (Fin (S.dim n)) (Fin (S.dim n)) R :=
  let E := Matrix.single a b 1
  let E' := Matrix.of fun x y : Fin (S.dim n) =>
    if (x : ℕ) = oppositePlace n b ∧ (y : ℕ) = oppositePlace n a then 1 else 0
  if S = .A ∨ S = .C ∧ (b : ℕ) = oppositePlace n a then E
  else if S = .C ∧ ¬ ((a : ℕ) < n ↔ (b : ℕ) < n) then E + E'
  else E - E'

end Published3
