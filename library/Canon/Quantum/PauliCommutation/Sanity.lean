import Canon.Quantum.PauliCommutation
import Canon.Lemmas.Quantum.PauliString
import Mathlib.Data.Finsupp.Basic
import Mathlib.Algebra.Module.ZMod

/-!
# Tests for the commutation form of Pauli operators

The tests give the table of the four Pauli matrices on one qubit, the bilinearity, symmetry and
vanishing on the diagonal, and compare the form with the commutation of the operators on the
Hilbert space of a finite register.
-/

namespace Quantum

namespace PauliCommutationTest

variable {ι : Type*}

/-- The form as a sum over the qubits of a finite register. -/
theorem pauliForm_eq_sum [Fintype ι] (P Q : ι →₀ ZMod 2 × ZMod 2) :
    pauliForm P Q = ∑ i, ((P i).1 * (Q i).2 + (P i).2 * (Q i).1) := by
  rw [pauliForm, Finsupp.sum_fintype]
  simp

/-- Two single-qubit operators on the same qubit. -/
theorem pauliForm_single_single (i : ι) (a b : ZMod 2 × ZMod 2) :
    pauliForm (Finsupp.single i a) (Finsupp.single i b) = a.1 * b.2 + a.2 * b.1 := by
  rw [pauliForm, Finsupp.sum_single_index]
  · simp
  · simp

/-- On one qubit `σˣ`, `σʸ`, `σᶻ` anticommute pairwise. -/
theorem pauliForm_anticommuting (i : ι) :
    pauliForm (Finsupp.single i ((1, 0) : ZMod 2 × ZMod 2)) (Finsupp.single i (0, 1)) = 1 ∧
      pauliForm (Finsupp.single i ((1, 0) : ZMod 2 × ZMod 2)) (Finsupp.single i (1, 1)) = 1 ∧
      pauliForm (Finsupp.single i ((0, 1) : ZMod 2 × ZMod 2)) (Finsupp.single i (1, 1)) = 1 := by
  simp only [pauliForm_single_single]
  decide

/-- On one qubit every Pauli matrix commutes with itself and with the identity. -/
theorem pauliForm_single_self (i : ι) (a : ZMod 2 × ZMod 2) :
    pauliForm (Finsupp.single i a) (Finsupp.single i a) = 0 ∧
      pauliForm (Finsupp.single i a) (Finsupp.single i 0) = 0 := by
  simp only [pauliForm_single_single]
  revert a
  decide

/-- Operators on different qubits commute. -/
theorem pauliForm_single_ne {i j : ι} (h : i ≠ j) (a b : ZMod 2 × ZMod 2) :
    pauliForm (Finsupp.single i a) (Finsupp.single j b) = 0 := by
  rw [pauliForm, Finsupp.sum_single_index] <;> simp [h]

/-- The form is additive in the first operator: a product anticommutes with `Q` when an odd
number of its factors do. -/
theorem pauliForm_add_left (P P' Q : ι →₀ ZMod 2 × ZMod 2) :
    pauliForm (P + P') Q = pauliForm P Q + pauliForm P' Q := by
  rw [pauliForm, pauliForm, pauliForm, Finsupp.sum_add_index'] <;> intros <;> simp
  ring

/-- The form is symmetric. -/
theorem pauliForm_comm [Fintype ι] (P Q : ι →₀ ZMod 2 × ZMod 2) :
    pauliForm P Q = pauliForm Q P := by
  simp only [pauliForm_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Every operator commutes with itself. -/
theorem pauliForm_self (P : ι →₀ ZMod 2 × ZMod 2) : pauliForm P P = 0 :=
  Finset.sum_eq_zero fun i _ => by
    have h : ∀ a b : ZMod 2, a * b + b * a = 0 := by decide
    exact h _ _

/-- On a finite register the form vanishes exactly when the operators `X(a) Z(b)` and
`X(c) Z(d)` with the patterns of the two sides commute. -/
theorem pauliForm_eq_zero_iff_commute [Fintype ι] [DecidableEq ι]
    (P Q : ι →₀ ZMod 2 × ZMod 2) :
    pauliForm P Q = 0 ↔
      Commute (pauliXString (fun i => (P i).1) * pauliZString (fun i => (P i).2))
        (pauliXString (fun i => (Q i).1) * pauliZString (fun i => (Q i).2)) := by
  set a := fun i => (P i).1 with ha
  set b := fun i => (P i).2 with hb
  set c := fun i => (Q i).1 with hc
  set d := fun i => (Q i).2 with hd
  have hform : pauliForm P Q = b ⬝ᵥ c + d ⬝ᵥ a := by
    rw [pauliForm_eq_sum, dotProduct, dotProduct, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [ha, hb, hc, hd]; ring
  have key : ∀ (a b c d : ι → ZMod 2),
      pauliXString a * pauliZString b * (pauliXString c * pauliZString d) =
        (if b ⬝ᵥ c = 0 then 1 else -1 : ℂ) • (pauliXString (a + c) * pauliZString (b + d)) := by
    intro a b c d
    rw [mul_assoc, ← mul_assoc (pauliZString b), pauliZString_mul_pauliXString]
    refine ContinuousLinearMap.ext fun ψ => ?_
    simp only [mul_apply_eq_comp, smul_apply, map_smul, ← pauliXString_mul, ← pauliZString_mul]
  have hne : pauliXString (a + c) * pauliZString (b + d) ≠ 0 := fun h => by
    have h1 := congrArg (fun O => O * (pauliZString (b + d) * pauliXString (a + c))) h
    simp only [zero_mul] at h1
    rw [mul_assoc, ← mul_assoc (pauliZString (b + d)), pauliZString_mul_self, one_mul,
      pauliXString_mul_self] at h1
    exact pauliZString_mul_pauliXString_ne_zero (0 : ι → ZMod 2) 0
      (by rw [pauliZString_zero, pauliXString_zero, one_mul, h1])
  rw [Commute, SemiconjBy, key, key, add_comm c a, add_comm d b,
    (smul_left_injective ℂ hne).eq_iff, hform]
  rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (b ⬝ᵥ c) with h | h <;>
    rcases (by decide : ∀ t : ZMod 2, t = 0 ∨ t = 1) (d ⬝ᵥ a) with h' | h' <;>
    simp [h, h', (by decide : (1 : ZMod 2) + 1 = 0)] <;> norm_num

end PauliCommutationTest

end Quantum
