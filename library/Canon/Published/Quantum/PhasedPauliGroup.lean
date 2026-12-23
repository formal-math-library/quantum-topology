/-
The group of Pauli operators with arbitrary phases.
-/
import Canon.Quantum.CliffordHierarchy

/-!
# The Pauli group with arbitrary phases

The Pauli operators of a register of qubits are products of the operators `σˣ`, `σʸ`, `σᶻ` on single
qubits, up to a phase.  When only the phases `1, i, -1, -i` are allowed they form the finite group
`Quantum.pauliGroup`.  Here every phase is allowed.

## Main definition

* `Published.Quantum.phasedPauliGroup ι`: the group of the Pauli operators with arbitrary phases.
-/

namespace Published.Quantum

open _root_.Quantum

/-- The group of Pauli operators of the register of qubits indexed by `ι`, with arbitrary phases:
the unitary operators `γ P₁ ⊗ ⋯ ⊗ Pₙ` in which every factor is one of `I, σˣ, σʸ, σᶻ` and `γ` is a
complex number, necessarily of absolute value `1`.  These are the products of a complex number and
an element of the finite Pauli group.

See more: bravyi-konig-classification-topologically-protected p.6 -/
def phasedPauliGroup (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) where
  carrier := phasedPauli ι
  one_mem' := ⟨1, 1, one_mem _, (one_smul ℂ _).symm⟩
  mul_mem' := by
    rintro W W' ⟨γ, P, hP, hW⟩ ⟨γ', P', hP', hW'⟩
    exact ⟨γ * γ', P * P', mul_mem hP hP', by
      rw [Submonoid.coe_mul, hW, hW', smul_mul_smul_comm, Submonoid.coe_mul]⟩
  inv_mem' := by
    rintro W ⟨γ, P, hP, hW⟩
    exact ⟨star γ, P⁻¹, inv_mem hP, by
      rw [← Unitary.star_eq_inv, ← Unitary.star_eq_inv, Unitary.coe_star, Unitary.coe_star, hW,
        star_smul]⟩

end Published.Quantum
