/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The phase gate

The states of one qubit have the basis of the bit strings `x : Fin 1 → Bool` of length one, as in
`Quantum.Gate`.

## Main definitions

* `Published3.Quantum.phaseGate z`: the gate `diag (1, z)`, for a complex number `z` of modulus one.
-/

namespace Published3.Quantum

/-- The phase gate with phase `z` on one qubit: the unitary matrix `diag (1, z)`, which fixes the
basis state `|0⟩` and multiplies the basis state `|1⟩` by the complex number `z` of modulus one.

See more: dklp-topological-quantum-memory p.50
Convention: the source's phase gate is the case `z = i`; for `z = e^{πi/4}` it is the `T` gate and for `z = -1` the Pauli matrix `σᶻ`. -/
def phaseGate (z : Circle) : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
  ⟨Matrix.diagonal fun x => if x 0 then (z : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext x
    cases h : x 0 <;> simp [h, Complex.mul_conj]⟩

end Published3.Quantum
