/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Computability.Quantum.Circuit
import Canon.Published3.Quantum.PhaseGate
import Canon.Quantum.Circuit
import Canon.Quantum.Pauli

/-!
# Tests for the phase gate

* Phases multiply (`phaseGate_mul`), and in a register of qubits the gate at the qubit `p`
  multiplies the basis state of the bit string `x` by `z` exactly when the bit `x p` is set
  (`placeGate_phaseGate`).
* The phases `-1`, `e^{πi/4}` and `i` give the Pauli matrix `σᶻ` (`phaseGate_neg_one`), the `T` gate
  (`phaseGate_exp_pi_div_four`) and the gate that conjugates `σˣ` to `σʸ`
  (`phaseGate_I_mul_pauliX`).
-/

namespace Published3.Quantum

namespace PhaseGateSanity

open Matrix

/-- Phases multiply. -/
theorem phaseGate_mul (z w : Circle) : phaseGate (z * w) = phaseGate z * phaseGate w := by
  refine Subtype.ext ?_
  show diagonal _ = diagonal _ * diagonal _
  rw [diagonal_mul_diagonal]
  congr 1
  funext x
  cases x 0 <;> simp

/-- Different phases give different gates. -/
theorem phaseGate_injective : Function.Injective phaseGate := fun z w h => by
  have h1 := congrFun (congrFun (congrArg Subtype.val h) fun _ => true) fun _ => true
  exact Circle.ext (by simpa [phaseGate] using h1)

/-- In a register of `n` qubits, the phase gate at the qubit `p` multiplies the basis state of a bit
string by the phase if the bit at `p` is set, and fixes it otherwise. -/
theorem placeGate_phaseGate (z : Circle) {n p : ℕ} (h : p + 1 ≤ n) :
    _root_.Quantum.placeGate (phaseGate z : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) n p h =
      diagonal fun x => if x ⟨p, h⟩ then (z : ℂ) else 1 := by
  ext x y
  by_cases hxy : x = y
  · subst hxy
    simp [_root_.Quantum.placeGate, phaseGate]
  · rw [diagonal_apply_ne _ hxy]
    simp only [_root_.Quantum.placeGate, of_apply]
    split_ifs with h1
    · refine diagonal_apply_ne _ fun h2 => hxy (funext fun i => ?_)
      by_cases hi : (i : ℕ) = p
      · have := congrFun h2 0
        simpa [← hi] using this
      · exact h1 i (by omega)
    · rfl

/-- A matrix on one qubit as an operator on the space of the library's Pauli operators. -/
noncomputable def asOperator (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    EuclideanSpace ℂ (Fin 1 → ZMod 2) →L[ℂ] EuclideanSpace ℂ (Fin 1 → ZMod 2) :=
  toEuclideanCLM (𝕜 := ℂ) (M.submatrix (fun x i => decide (x i = 1)) fun x i => decide (x i = 1))

/-- A bit is `0` or `1`. -/
theorem zmod_two_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by
  decide

/-- The entries of the phase gate on the space of the library's Pauli operators. -/
theorem phaseGate_submatrix (z : Circle) :
    (phaseGate z : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix
        (fun (x : Fin 1 → ZMod 2) i => decide (x i = 1)) (fun x i => decide (x i = 1)) =
      diagonal fun x => if x 0 = 1 then (z : ℂ) else 1 := by
  refine (submatrix_diagonal _ _ fun x y h => funext fun i => ?_).trans ?_
  · have h1 := congrFun h i
    generalize x i = a at h1
    generalize y i = b at h1
    revert a b
    decide
  · simp

/-- For the phase `-1` the gate is the Pauli operator `σᶻ`. -/
theorem phaseGate_neg_one :
    asOperator (phaseGate (Circle.exp Real.pi) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      _root_.Quantum.pauliZ 0 := by
  refine congrArg (toEuclideanCLM (𝕜 := ℂ)) ((phaseGate_submatrix _).trans (congrArg diagonal ?_))
  funext x
  obtain h | h := zmod_two_cases (x 0) <;> simp [h]

/-- **The phase gate of the source** conjugates `σˣ` to `σʸ`. -/
theorem phaseGate_I_mul_pauliX :
    asOperator (phaseGate (Circle.exp (Real.pi / 2)) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
        _root_.Quantum.pauliX 0 =
      _root_.Quantum.pauliY 0 *
        asOperator (phaseGate (Circle.exp (Real.pi / 2)) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  have hI : Complex.exp (Real.pi / 2 * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    simp
  rw [asOperator, phaseGate_submatrix, _root_.Quantum.pauliX, _root_.Quantum.pauliY, ← map_mul,
    ← map_mul]
  congr 1
  ext x y
  rw [diagonal_mul, mul_diagonal, of_apply, of_apply]
  by_cases h : x = y + Pi.single 0 1
  · subst h
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    obtain h | h := zmod_two_cases (y 0) <;> simp [h, h2, hI]
  · simp [h]

/-- For the phase `e^{πi/4}` the gate is the `T` gate. -/
theorem phaseGate_exp_pi_div_four (x y : Fin 1 → Bool) :
    (phaseGate (Circle.exp (Real.pi / 4)) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) x y =
      (QuantumComputing.tGate : Matrix (Fin 1 → Fin 2) (Fin 1 → Fin 2) ℂ)
        (fun i => if x i then 1 else 0) (fun i => if y i then 1 else 0) := by
  have hxy : (fun i => x i) = y ↔ x 0 = y 0 :=
    ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Subsingleton.elim i 0, h]⟩
  simp only [phaseGate, diagonal_apply, QuantumComputing.tGate, QuantumComputing.unitaryReindex,
    reindex_apply, submatrix_apply]
  cases h : x 0 <;> cases h' : y 0 <;> simp_all

end PhaseGateSanity

end Published3.Quantum
