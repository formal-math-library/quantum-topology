import Canon.Computability.Quantum.Circuit
import Canon.Quantum.ProductOperator
import Canon.Quantum.QubitSpace

/-!
# Hadamard gates on some of the qubits of a register

Quantum algorithms and the theory of codes often apply the Hadamard gate to several qubits at the
same time. On the chosen qubits this exchanges the two bases of eigenvectors of the Pauli operators
`σᶻ` and `σˣ`, and it leaves the other qubits alone.

## Main definition

* `Published.Quantum.hadamardOn S`: the Hadamard gate on each of the qubits in `S`.
-/

namespace Published.Quantum

open _root_.Quantum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator on a register of qubits that applies the **Hadamard gate** to each qubit in the set
`S`, all at once, and nothing to the others: the tensor product of one copy of the Hadamard matrix
for every qubit in `S` with the identity of all the other qubits. For the set of all `n` qubits it
is the bitwise operation `H^{⊗n}`.

Original citation: Nielsen, Chuang, Quantum Computation and Quantum Information.
See more: de Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415, §2.1, around (2.1) -/
noncomputable def hadamardOn (S : Finset ι) : QubitSpace ι →L[ℂ] QubitSpace ι :=
  tensorOp fun i =>
    if i ∈ S then
      (QuantumComputing.hadamard : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ).submatrix
        (fun b _ => b) fun b _ => b
    else 1

end Published.Quantum
