/-
Generalized Toffoli gates and reversible circuits.
-/
import Canon.Quantum.Circuit
import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Matrix.Permutation

/-!
# Reversible circuits

A classical register has the wires `ι`, and its states are the bit strings `x : ι → Bool`.  A
generalized Toffoli gate flips one wire when certain others are all `1`; a reversible circuit is a
finite sequence of such gates, and it permutes the bit strings.

## Main definitions

* `Published3.Quantum.generalizedToffoli C t`: the gate with the controls `C` and the target `t`.
* `Published3.Quantum.reversibleCircuit c`: the permutation computed by a list of such gates.
* `Published3.Quantum.multiControlledNot k`: the `k`-controlled NOT gate as a quantum gate.
-/

namespace Published3.Quantum

variable {ι : Type*} [DecidableEq ι]

/-- The **generalized Toffoli gate**, or multi-controlled NOT, with the control wires `C` and the
target wire `t`: the bit `x t` is replaced by its sum modulo two with the product of the bits `x i`,
`i ∈ C`, so that it is flipped exactly when all the controls are `1`; the other wires keep their
bits.  With one control it is the controlled NOT, with two the Toffoli gate.

See more: standard notion (generalized AND/NAND gate; Shende, Prasad, Markov and Hayes, Synthesis of Reversible
Logic Circuits, arXiv:quant-ph/0207001, Definition 2 (after Toffoli, 1980); Saeedi and Markov,
Synthesis and Optimization of Reversible Circuits, arXiv:1110.2574; de Wolf, Quantum Computing:
Lecture Notes, arXiv:1907.09415)
See more: dklp-topological-quantum-memory p.50
Convention: if the target is listed among the controls it is left out there, so that the gate is always reversible. -/
def generalizedToffoli (C : Finset ι) (t : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm
    (fun x => Function.update x t (x t ^^ decide (∀ i ∈ C.erase t, x i = true))) fun x => by
      have h : (∀ i ∈ C.erase t, Function.update x t
          (x t ^^ decide (∀ i ∈ C.erase t, x i = true)) i = true) ↔ ∀ i ∈ C.erase t, x i = true :=
        forall₂_congr fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      simp only [h, Function.update_self, Function.update_idem, Bool.xor_assoc, Bool.xor_self,
        Bool.xor_false, Function.update_eq_self]

/-- The permutation of the bit strings computed by a **reversible circuit**, given as the list of
its generalized Toffoli gates (controls, target); the first gate of the list acts first.

Original citation: Toffoli, Reversible computing.
See more: standard notion (reversible combinational circuit; Shende, Prasad, Markov and Hayes, Synthesis of
Reversible Logic Circuits, arXiv:quant-ph/0207001, Definitions 3 and 4 (after Toffoli, 1980); Saeedi
and Markov, Synthesis and Optimization of Reversible Circuits, arXiv:1110.2574, Section 2) -/
def reversibleCircuit : List (Finset ι × ι) → Equiv.Perm (ι → Bool)
  | [] => 1
  | g :: c => reversibleCircuit c * generalizedToffoli g.1 g.2

/-- The permutation of the bit strings of length `k + 1` given by the **`k`-controlled NOT**: it
flips the last bit when the first `k` bits are all `1`.

See more: standard notion (multi-controlled NOT; Barenco et al., Elementary gates for quantum computation)
Convention: the target is the last bit. -/
def multiControlledNot (k : ℕ) : Equiv.Perm (Fin (k + 1) → Bool) :=
  generalizedToffoli Finset.univ (Fin.last k)

/-- The quantum gate of a reversible function `σ` of `k` bits: it sends the basis vector `|y⟩` to
the basis vector `|σ y⟩`. -/
def permutationGate {k : ℕ} (σ : Equiv.Perm (Fin k → Bool)) : Quantum.Gate :=
  ⟨k, σ⁻¹.permMatrix ℂ, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul, inv_inv, mul_inv_cancel, Matrix.permMatrix_one]⟩

/-- The **`k`-controlled NOT gate** `Λ_k(X)` on `k + 1` qubits: it sends `|x₁ … x_k, y⟩` to
`|x₁ … x_k, y ⊕ x₁ ⋯ x_k⟩`.

See more: standard notion (multi-controlled NOT; Barenco et al., Elementary gates for quantum computation)
See more: dklp-topological-quantum-memory p.50
Convention: the target is the last qubit. -/
def multiControlledNotGate (k : ℕ) : Quantum.Gate :=
  permutationGate (multiControlledNot k)

end Published3.Quantum
