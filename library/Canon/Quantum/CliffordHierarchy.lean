import Canon.Quantum.Stabilizer
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# The Clifford group and the Clifford hierarchy

The levels of the hierarchy of Gottesman and Chuang on a register of qubits are defined by
recursion from the Pauli operators with arbitrary phases: a unitary is in the next level when it
conjugates every Pauli operator into the level before. The second level is the Clifford group.

## Main definitions

* `Quantum.cliffordGroup`: the Clifford group.
* `Quantum.cliffordHierarchy`: the levels of the hierarchy.
-/

namespace Quantum

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The Clifford group of a register of qubits: the unitary operators `W` with `W P W†` in the
Pauli group for every element `P` of the Pauli group, written as the normalizer of the Pauli group
in the group of unitary operators. As the Pauli group is finite, the two descriptions agree.

See more: bravyi-konig-classification-topologically-protected p.2
Convention: the overall phase of a Clifford operator is arbitrary: every scalar of absolute value `1` is a member. -/
noncomputable def cliffordGroup : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :=
  Subgroup.normalizer (pauliGroup ι : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)))

/-- The unitary operators `z P` with `z` a complex number, necessarily of absolute value `1`, and
`P` in the Pauli group: the Pauli operators up to an arbitrary overall phase. -/
def phasedPauli : Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :=
  {W | ∃ z : ℂ, ∃ P ∈ pauliGroup ι,
    (W : QubitSpace ι →L[ℂ] QubitSpace ι) = z • (P : QubitSpace ι →L[ℂ] QubitSpace ι)}

/-- The Clifford hierarchy on a register of qubits. Level `1` consists of the Pauli operators up to
an arbitrary overall phase: the unitary operators `z P` with `z` a complex number and `P` in the
Pauli group. Level `j + 1`, for `j ≥ 1`, consists of the unitary operators `W` with `W Q W†` in
level `j` for every `Q` of level `1`.

See more: bravyi-konig-classification-topologically-protected p.2
Convention: overall phases are allowed in every level; level `0`, which the source does not define, is empty. -/
def cliffordHierarchy : ℕ → Set (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))
  | 0 => ∅
  | 1 => phasedPauli ι
  | j + 2 => {W | ∀ Q ∈ phasedPauli ι, W * Q * W⁻¹ ∈ cliffordHierarchy (j + 1)}

end Quantum
