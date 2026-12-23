/-
Points of the quantum special linear group.
-/
import Canon.Lemmas.QuantumMatrix.Basic

/-!
# Points of the quantum special linear group

The quantum group `SL_q(n)` has no elements, but it has points over every algebra `B`: matrices
with entries in `B` that satisfy the relations of its coordinate ring `O_q(SL_n)`.

## Main definitions

* `Published3.IsQuantumSLPoint q X`: `X` is a point of `SL_q(n)`.
-/

universe u v

namespace Published3

open QuantumGroup

variable {R : Type u} [CommRing R] (q : Rˣ) {n : ℕ} {B : Type v} [Ring B] [Algebra R B]

/-- The matrix `X`, with entries in an algebra `B` that need not be commutative, is a **point of the
quantum special linear group** `SL_q(n)` over `B`: every `2 × 2` submatrix, with the rows `a b`
and `c d`, satisfies the relations `b a = q a b`, `d c = q c d`, `c a = q a c`, `d b = q b d`,
`b c = c b` and `d a - a d = (q - q⁻¹) b c` of a quantum matrix, and the quantum determinant of `X`
is `1`.

See more: douglas-quantum-traces-sl p.18
See more: douglas-quantum-traces-sl p.17 -/
structure IsQuantumSLPoint (X : Fin n → Fin n → B) : Prop where
  /-- The matrix is a quantum matrix. -/
  isQMatrix : IsQMatrix q X
  /-- Its quantum determinant is one. -/
  qdet_eq_one : qdet q X = 1

end Published3
