/-
Tests for controlled gates and the quantum multiplexor.
-/
import Canon.Published3.Quantum.ControlledGate
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic

/-!
# Tests for controlled gates

* The quantum multiplexor is a block-diagonal matrix with the two given blocks, and it is
  `Id ⊗ g` when they agree; every multiplexor is a controlled gate after an uncontrolled one.
* The controlled NOT has the usual matrix, and controlling it once more gives the Toffoli gate.
* Controlling a phase, a gate on no qubits, gives the phase gate `diag(1, z)`.
-/

namespace Published3.Quantum

namespace ControlledGateSanity

variable {k : ℕ} (g g₀ g₁ h : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)

/-- The multiplexor is the block-diagonal matrix with the blocks `g₀` and `g₁`, the first qubit
telling the block. -/
theorem multiplexor_eq_blockDiagonal (x y : Fin (k + 1) → Bool) :
    multiplexor g₀ g₁ x y =
      Matrix.blockDiagonal (fun b : Bool => if b then g₁ else g₀) (Fin.tail x, x 0)
        (Fin.tail y, y 0) := by
  rw [multiplexor, Matrix.of_apply, Matrix.blockDiagonal_apply]

/-- Applying the same operator in both cases is applying it to the last `k` qubits. -/
theorem multiplexor_self : multiplexor g g = Quantum.placeGate g (k + 1) 1 (by omega) := by
  ext x y
  have h1 : (∀ i : Fin (k + 1), (i : ℕ) < 1 ∨ 1 + k ≤ (i : ℕ) → x i = y i) ↔ x 0 = y 0 :=
    ⟨fun h => h 0 (Or.inl (by simp)), fun h i hi => by
      have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [this, h]⟩
  have h2 : ∀ j : Fin k, (⟨1 + (j : ℕ), by omega⟩ : Fin (k + 1)) = j.succ := fun j =>
    Fin.ext (by simp [add_comm])
  simp only [multiplexor, ite_self, Quantum.placeGate, Matrix.of_apply, h1, h2]
  rfl

/-- When the control is `0` nothing happens. -/
theorem controlled_cons_false (u v : Fin k → Bool) (b : Bool) :
    controlled g (Fin.cons b u) (Fin.cons false v) = if b = false ∧ u = v then 1 else 0 := by
  cases b <;> simp [controlled, multiplexor, Matrix.one_apply]

/-- When the control is `1` the operator is applied to the other qubits. -/
theorem controlled_cons_true (u v : Fin k → Bool) (b : Bool) :
    controlled g (Fin.cons b u) (Fin.cons true v) = if b = true then g u v else 0 := by
  cases b <;> simp [controlled, multiplexor]

/-- Controlling respects products. -/
theorem controlled_mul : controlled g * controlled h = controlled (g * h) := by
  rw [controlled, controlled, controlled, multiplexor_mul, one_mul]

/-- Controlling the identity gives the identity. -/
theorem controlled_one : controlled (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 1 :=
  multiplexor_one_one

/-- A multiplexor of unitary operators is a controlled operator followed by an operator on the last
`k` qubits alone. -/
theorem multiplexor_eq_placeGate_mul_controlled (hg : g₀ ∈ Matrix.unitaryGroup (Fin k → Bool) ℂ) :
    multiplexor g₀ g₁ =
      Quantum.placeGate g₀ (k + 1) 1 (by omega) * controlled (star g₀ * g₁) := by
  rw [← multiplexor_self, controlled, multiplexor_mul, mul_one, ← mul_assoc,
    Matrix.mem_unitaryGroup_iff.1 hg, one_mul]

/-- The NOT gate on one qubit. -/
def notMatrix : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun x y => if x 0 = !y 0 then 1 else 0

/-- The controlled NOT sends `|a, b⟩` to `|a, a ⊕ b⟩`. -/
theorem controlled_notMatrix (a b c d : Bool) :
    controlled notMatrix ![c, d] ![a, b] = if c = a ∧ d = (a ^^ b) then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [controlled, multiplexor, notMatrix, Matrix.one_apply, funext_iff]

/-- Controlling the controlled NOT gives the Toffoli gate `|a, b, c⟩ ↦ |a, b, c ⊕ ab⟩`. -/
theorem controlled_controlled_notMatrix (x y : Fin 3 → Bool) :
    controlled (controlled notMatrix) x y =
      if x = ![y 0, y 1, y 2 ^^ (y 0 && y 1)] then 1 else 0 := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, x = ![a, b, c] := ⟨x 0, x 1, x 2, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨a', b', c', rfl⟩ : ∃ a b c, y = ![a, b, c] :=
    ⟨y 0, y 1, y 2, by ext i; fin_cases i <;> rfl⟩
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp [controlled, multiplexor, notMatrix, Matrix.one_apply, funext_iff, Fin.forall_fin_succ]

/-- Controlling the phase `z`, a matrix on no qubits, gives the phase gate `diag(1, z)`. -/
theorem controlled_phase (z : ℂ) :
    controlled (Matrix.of fun _ _ : Fin 0 → Bool => z) =
      Matrix.diagonal fun x : Fin 1 → Bool => if x 0 then z else 1 := by
  ext x y
  obtain ⟨a, rfl⟩ : ∃ a, x = ![a] := ⟨x 0, by ext i; fin_cases i; rfl⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = ![b] := ⟨y 0, by ext i; fin_cases i; rfl⟩
  cases a <;> cases b <;>
    simp [controlled, multiplexor, Matrix.diagonal, funext_iff]

/-- The controlled gate has one qubit more, and its matrix is the controlled operator. -/
theorem controlledGate_eq (g : Quantum.Gate) :
    (controlledGate g).1 = g.1 + 1 ∧ (controlledGate g).2.1 = controlled g.2.1 :=
  ⟨rfl, rfl⟩

/-- The controlled gate of a phase `z`, a gate on no qubits, is the phase gate `diag(1, z)`. -/
theorem controlledGate_phase (u : Matrix.unitaryGroup (Fin 0 → Bool) ℂ) :
    (controlledGate ⟨0, u⟩).2.1 =
      Matrix.diagonal fun x : Fin 1 → Bool => if x 0 then u.1 default default else 1 := by
  have h : u.1 = Matrix.of fun _ _ => u.1 default default := by
    ext x y
    rw [Subsingleton.elim x default, Subsingleton.elim y default, Matrix.of_apply]
  exact (congrArg controlled h).trans (controlled_phase _)

end ControlledGateSanity

end Published3.Quantum
