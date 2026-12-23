import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Quantum circuits over a gate set and universal gate sets

The states of a register of `n` qubits have the basis of bit strings `x : Fin n → Bool`, the qubit
`0` being the leftmost tensor factor, so that an operator on the register is a matrix with rows
and columns indexed by `Fin n → Bool`. A gate is a unitary matrix on `k` qubits for some `k`, and
a gate set is a family `G : ι → Quantum.Gate` of gates; a finite gate set is a family indexed by
`Fin N`.

* `Quantum.placeGate g n p h`: the matrix `Id_p ⊗ g ⊗ Id_q` on `n` qubits.
* `Quantum.circuitMatrix G n c`: the `n`-qubit circuit over `G` with the list of steps `c`.
* `Quantum.IsUniversalGateSet G`: the circuits over `G` are dense in `SU(2ⁿ)` up to phases.
* `Quantum.measureProb U x A`: the probability that a measurement of all the qubits of `U |x⟩`
  gives a bit string in `A`.
-/

namespace Quantum

/-- A gate: a unitary matrix on `k` qubits, for some number `k` of qubits. -/
abbrev Gate : Type :=
  Σ k : ℕ, Matrix.unitaryGroup (Fin k → Bool) ℂ

/-- The matrix `Id_p ⊗ g ⊗ Id_q` on `n = p + k + q` qubits, for a matrix `g` on `k` qubits: it
acts by `g` on the qubits `p, …, p + k - 1` and as the identity on the others. Its entry at the
bit strings `(x, y)` is the entry of `g` at the restrictions of `x` and `y` to these `k` qubits
when `x` and `y` agree on all the other qubits, and `0` otherwise. -/
def placeGate {k : ℕ} (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (n p : ℕ) (h : p + k ≤ n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun x y =>
    if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i then
      g (fun j => x ⟨p + j, by omega⟩) (fun j => y ⟨p + j, by omega⟩)
    else 0

/-- The matrix of one step `(i, p)` of a circuit on `n` qubits over the gate set `G`: the gate
`G i` applied to the qubits `p, p + 1, …` of the register, that is `Id_p ⊗ G i ⊗ Id_q`. A step
whose gate does not fit into the register is the identity. -/
def stepMatrix {ι : Type*} (G : ι → Gate) (n : ℕ) (s : ι × ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  if h : s.2 + (G s.1).1 ≤ n then placeGate (G s.1).2.1 n s.2 h else 1

/-- The `n`-qubit quantum circuit over the gate set `G` described by the list of steps `c`: the
composite of the matrices `Id_p ⊗ G i ⊗ Id_q` for the steps `(i, p)` of `c`, the first step of the
list being applied first. The `n`-qubit circuits over `G` are the matrices of this form.

See more: rowell-wang-math-tqc p.20
Convention: a gate set is a family of gates, so that a circuit is described by the list of its steps (gate index, position of its first qubit), first step first; a step whose gate does not fit into the `n` qubits is skipped. -/
def circuitMatrix {ι : Type*} (G : ι → Gate) (n : ℕ) :
    List (ι × ℕ) → Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | [] => 1
  | s :: c => circuitMatrix G n c * stepMatrix G n s

/-- The gate set `G` is universal: for every `n`, every matrix of `SU(2ⁿ)` is a limit of matrices
`z • U` with `U` an `n`-qubit circuit over `G` and `z` a complex number of absolute value `1`.

See more: rowell-wang-math-tqc p.20
Convention: density is up to overall phases (the circuits need not have determinant `1`, as for the Hadamard gate), in agreement with Theorem 3.2 of the source; all `n` are required, including `n = 0` and `n = 1`. -/
def IsUniversalGateSet {ι : Type*} (G : ι → Gate) : Prop :=
  ∀ n : ℕ, (Matrix.specialUnitaryGroup (Fin n → Bool) ℂ : Set (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) ⊆
    closure {V | ∃ (z : ℂ) (c : List (ι × ℕ)), ‖z‖ = 1 ∧ V = z • circuitMatrix G n c}

/-- The probability that a measurement of all the qubits of the state `U |x⟩` in the basis of bit
strings gives a bit string in the set `A`: the sum over `y ∈ A` of the squared absolute values
`|U y x|²` of the amplitudes of `U |x⟩`. -/
noncomputable def measureProb {n : ℕ} (U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (x : Fin n → Bool) (A : Set (Fin n → Bool)) : ℝ :=
  ∑ y : Fin n → Bool, A.indicator (fun y => Complex.normSq (U y x)) y

end Quantum
