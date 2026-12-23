/-
Controlled gates and the quantum multiplexor.
-/
import Canon.Quantum.Circuit
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Controlled gates

A control qubit is put in front of a register of `k` qubits.  The quantum multiplexor applies one of
two operators to the register, according to the control qubit; the controlled gate applies the given
gate when the control qubit is `1` and does nothing when it is `0`.

## Main definitions

* `Published3.Quantum.multiplexor g₀ g₁`: the quantum multiplexor.
* `Published3.Quantum.controlled g`: the operator `g` controlled by a first qubit.
* `Published3.Quantum.controlledGate g`: the controlled gate of a gate.
-/

namespace Published3.Quantum

variable {k : ℕ}

/-- The **quantum multiplexor** of two operators on `k` qubits: the block-diagonal operator on
`k + 1` qubits that applies `g₀` to the last `k` qubits when the first qubit is `0` and `g₁` when it
is `1`.

See more: standard notion (quantum multiplexor; Shende, Bullock, Markov, Synthesis of quantum logic circuits)
Convention: the select qubit is the first one; stated for all matrices, unitary or not. -/
def multiplexor (g₀ g₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  Matrix.of fun x y =>
    if x 0 = y 0 then (if x 0 then g₁ else g₀) (Fin.tail x) (Fin.tail y) else 0

/-- The **controlled operator** `Λ(g)` of an operator `g` on `k` qubits: it applies `g` to the last
`k` qubits conditioned on the first qubit, that is, when this qubit is `1`, and is the identity when
it is `0`.

See more: aharonov-jones-landau p.5
See more: dklp-topological-quantum-memory p.50
Convention: the control is the first qubit; stated for all matrices, unitary or not. -/
def controlled (g : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
  multiplexor 1 g

/-- Quantum multiplexors are multiplied block by block. -/
theorem multiplexor_mul (a b c d : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    multiplexor a b * multiplexor c d = multiplexor (a * c) (b * d) := by
  ext x y
  rw [Matrix.mul_apply, ← (Fin.consEquiv fun _ : Fin (k + 1) => Bool).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases h : x 0 <;> cases h' : y 0 <;> simp [multiplexor, Matrix.mul_apply, h, h', Fin.consEquiv]

/-- The adjoint of a quantum multiplexor is taken block by block. -/
theorem conjTranspose_multiplexor (a b : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    (multiplexor a b).conjTranspose = multiplexor a.conjTranspose b.conjTranspose := by
  ext x y
  cases h : x 0 <;> cases h' : y 0 <;> simp [multiplexor, h, h']

/-- The quantum multiplexor of two identities is the identity. -/
theorem multiplexor_one_one : multiplexor (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) 1 = 1 := by
  ext x y
  rw [multiplexor, Matrix.of_apply, ite_self, Matrix.one_apply, Matrix.one_apply]
  have h : x = y ↔ x 0 = y 0 ∧ Fin.tail x = Fin.tail y := by
    rw [← Fin.cons_self_tail x, ← Fin.cons_self_tail y, Fin.cons_inj]
    simp
  by_cases h0 : x 0 = y 0 <;> simp [h, h0]

/-- The **controlled gate** `Λ(g)` of a gate `g`: the gate with one qubit more, put in front, that
applies `g` to the other qubits conditioned on this one.

See more: aharonov-jones-landau p.5
See more: dklp-topological-quantum-memory p.50
Convention: the control is the first qubit. -/
def controlledGate (g : Quantum.Gate) : Quantum.Gate :=
  ⟨g.1 + 1, controlled g.2.1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, controlled,
      conjTranspose_multiplexor, multiplexor_mul, ← Matrix.star_eq_conjTranspose g.2.1,
      Matrix.mem_unitaryGroup_iff.1 g.2.2, Matrix.conjTranspose_one, one_mul, multiplexor_one_one]⟩

end Published3.Quantum
