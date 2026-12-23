/-
Quantum matrices.
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Quantum matrices

A quantum matrix is a matrix over a possibly non-commutative algebra whose entries satisfy the
defining relations of the quantum matrix algebra `O_q(M_n)`.

## Main definition

* `Published2.QuantumMatrix.IsQuantumMatrix q X`: the matrix `X` is a quantum matrix for `q`.
-/

namespace Published2.QuantumMatrix

/-- An `m × n` matrix `X` with entries in an `R`-algebra `B` is a **quantum matrix** for the unit
`q` of `R` when its entries satisfy the four families of relations below, for all rows `i < j` and
columns `k < l`: the relations of every `2 × 2` submatrix.  The square quantum matrices are the
`B`-points of the quantum matrix algebra.

See more: douglas-quantum-traces-sl p.18
See more: le-yu-quantum-traces-sl p.20
Convention: `ba = q ab` for two entries `a`, `b` of a row in this order, and likewise in a column, as in Douglas and in `QuantumGroup.OqSL`; the quantum matrices of Lê–Yu for `q` are those for `q⁻¹` here. A single row or column has to satisfy its relations as well. -/
structure IsQuantumMatrix {R B : Type*} [CommRing R] [Ring B] [Algebra R B] (q : Rˣ) {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) B) : Prop where
  /-- Two entries of a row. -/
  row (i : Fin m) {k l : Fin n} : k < l → X i l * X i k = (q : R) • (X i k * X i l)
  /-- Two entries of a column. -/
  column {i j : Fin m} (k : Fin n) : i < j → X j k * X i k = (q : R) • (X i k * X j k)
  /-- The two entries of the antidiagonal of a `2 × 2` submatrix commute. -/
  antidiagonal {i j : Fin m} {k l : Fin n} : i < j → k < l → X i l * X j k = X j k * X i l
  /-- The commutator of the two entries of the diagonal of a `2 × 2` submatrix. -/
  diagonal {i j : Fin m} {k l : Fin n} : i < j → k < l →
    X j l * X i k - X i k * X j l = ((q : R) - ↑q⁻¹) • (X i l * X j k)

end Published2.QuantumMatrix
