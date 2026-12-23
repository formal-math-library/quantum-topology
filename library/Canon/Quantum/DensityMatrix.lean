import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Density matrices and energies

A mixed state of a system with finitely many configurations is a density matrix: a positive
semidefinite matrix of trace `1`. Its energy for a Hamiltonian is the expectation value
`Tr (H ρ)`.

## Main definitions

* `Quantum.IsDensityMatrix`: the density matrices.
* `Quantum.energy`: the expectation value of an operator in a state.
-/

open scoped ComplexOrder

namespace Quantum

variable {κ : Type*} [Fintype κ]

/-- A density matrix on a system with the finite set `κ` of basis states: a positive semidefinite
complex matrix with trace `1`.

See more: standard textbooks -/
structure IsDensityMatrix {κ : Type*} [Fintype κ] (ρ : Matrix κ κ ℂ) : Prop where
  /-- the matrix is positive semidefinite, in particular Hermitian -/
  posSemidef : ρ.PosSemidef
  /-- the probabilities sum to one -/
  trace_eq_one : ρ.trace = 1

/-- The energy `Tr (H ρ)` of the state `ρ` for the Hamiltonian `H`, the operator being read as its
matrix in the basis of configurations.

See more: abn-nlts-hamiltonians-good p.3
Convention: the value is the real part of the trace, which is the whole trace when `H` and `ρ` are Hermitian, the domain of the notion. -/
noncomputable def energy [DecidableEq κ] (H : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (ρ : Matrix κ κ ℂ) : ℝ :=
  ((Matrix.toEuclideanCLM (𝕜 := ℂ)).symm H * ρ).trace.re

end Quantum
