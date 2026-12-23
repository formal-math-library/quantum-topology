import Canon.Quantum.Stabilizer

/-!
# Encodings of logical qubits in a stabilizer code

An encoded gate of a code is an operator on `k` logical qubits only with respect to a basis of the
code space. For a stabilizer code the basis is chosen so that the encoded Pauli operators are
products of physical Pauli operators.

## Main definitions

* `Quantum.IsPauliEncoding`: encodings that carry logical Pauli operators to physical ones.
-/

namespace Quantum

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The linear isometry `V` from the space of a register of logical qubits, indexed by `κ`, into
the space of the physical register is an encoding of the stabilizer code of `S`: the group `S` is
a stabilizer group, the image of `V` is its code space, and the Pauli group on `κ` consists
exactly of the operators that physical Pauli operators encode. A physical Pauli operator `Q`
encodes the operator `P` when `Q V = V P`; it then preserves the code space and `P = V† Q V`.

See more: bravyi-konig-classification-topologically-protected p.6 ; bravyi-konig-classification-topologically-protected p.3
Convention: the logical qubits are indexed by any finite type `κ`, `k` qubits being the case `Fin k`; both Pauli groups have the phases `±1, ±i`. -/
structure IsPauliEncoding (S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)))
    (V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι) : Prop where
  /-- the code is a stabilizer code -/
  isStabilizerGroup : IsStabilizerGroup S
  /-- the image is the code space -/
  range_eq : V.toLinearMap.range = stabilizerCodeSpace S
  /-- the encoded Pauli group is that of the logical qubits -/
  mem_pauliGroup_iff : ∀ P : unitary (QubitSpace κ →L[ℂ] QubitSpace κ),
    P ∈ pauliGroup κ ↔ ∃ Q ∈ pauliGroup ι, ∀ ψ : QubitSpace κ,
      (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) =
        V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) ψ)

end Quantum
