/-
Correctable sets of qubits of a stabilizer code.
-/
import Canon.Quantum.Stabilizer

/-!
# Correctable sets of qubits

The qubits of a correctable set carry nothing of the encoded state of a stabilizer code: a Pauli
operator that acts on these qubits only, and leads from the code space to itself, does not change an
encoded state. The code can then recover from the loss of all the qubits of the set.

## Main definitions

* `Published.Stabilizer.IsCorrectable`: correctable sets of qubits of a stabilizer code.
-/

open Quantum

namespace Published.Stabilizer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A set `M` of physical qubits is **correctable** for the stabilizer code of the group `S` when
every logical Pauli operator supported inside `M` acts on the code space as a scalar. A logical Pauli
operator is a Pauli operator that maps the code space to itself.

See more: bravyi-konig-classification-topologically-protected p.7
Convention: the encoded operator is the restriction of the logical operator to the code space; a set is correctable when the code can recover from the loss of its qubits, so subsets of a correctable set are correctable. -/
def IsCorrectable (S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))) (M : Set ι) : Prop :=
  ∀ P ∈ pauliGroup ι, support (P : QubitSpace ι →L[ℂ] QubitSpace ι) ⊆ M →
    (∀ ψ ∈ stabilizerCodeSpace S,
      (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ ∈ stabilizerCodeSpace S) →
    ∃ c : ℂ, ∀ ψ ∈ stabilizerCodeSpace S, (P : QubitSpace ι →L[ℂ] QubitSpace ι) ψ = c • ψ

end Published.Stabilizer
