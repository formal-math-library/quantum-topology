/-
The Hadamard test of a matrix.
-/
import Canon.Computability.Quantum.Circuit

/-!
# The Hadamard test

A quantum computer that can apply a unitary matrix `Q` to a state `α` estimates the real part of
`⟨α, Q α⟩` by measuring one further qubit.

## Main definitions

* `Published3.hadamardTest`: the circuit of the Hadamard test, before the measurement.
-/

namespace Published3

open Matrix Kronecker QuantumComputing

/-- The circuit of the **Hadamard test** of the matrix `Q`. It acts on one further qubit, the first
factor, and on the register of `Q`: a Hadamard gate is applied to the qubit, then `Q` is applied to
the register if the qubit is `1` and nothing if it is `0`, and then a Hadamard gate is applied to
the qubit once more. Started in `|0⟩ ⊗ α` and followed by a measurement of the qubit, it shows `0`
with the probability `(1 + Re ⟨α, Q α⟩) / 2` when `Q` is unitary and `α` is a unit vector.

See more: aharonov-jones-landau p.5
Convention: `Q` may be any square matrix; the circuit is unitary when `Q` is. -/
noncomputable def hadamardTest {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℂ) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℂ :=
  let H : Matrix (Fin 2) (Fin 2) ℂ := unitaryReindex (Equiv.funUnique (Fin 1) (Fin 2)) hadamard
  H ⊗ₖ 1 * (!![1, 0; 0, 0] ⊗ₖ 1 + !![0, 0; 0, 1] ⊗ₖ Q) * H ⊗ₖ 1

end Published3
