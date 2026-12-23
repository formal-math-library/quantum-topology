import Canon.Quantum.CubicCode.Qubit
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic

/-!
# Tests for the qubits of Haah's cubic code

The tests count the qubits of a torus, of a single site of `ℤ³` and of a cube of `ℤ³`.
-/

namespace Quantum

namespace CubicCode

namespace CubicCodeTest

/-- The torus of side `L` carries `2 L ^ 3` qubits, two at each of its `L ^ 3` sites. -/
theorem card_qubit (L : ℕ) : Nat.card (Qubit (ZMod L)) = 2 * L ^ 3 := by
  simp [Nat.card_fun, mul_comm]

/-- The torus of side `1` is a single site, with two qubits. -/
theorem card_qubit_one : Nat.card (Qubit (ZMod 1)) = 2 := by
  simp

/-- There are exactly two different qubits at each site of `ℤ³`, and any third one equals one of
them. -/
theorem two_qubits_per_site (p : Fin 3 → ℤ) :
    ∃ a b : Qubit ℤ, a ≠ b ∧ a.1 = p ∧ b.1 = p ∧ ∀ c : Qubit ℤ, c.1 = p → c = a ∨ c = b := by
  refine ⟨(p, 0), (p, 1), by simp, rfl, rfl, fun c hc => ?_⟩
  obtain ⟨x, j⟩ := c
  obtain rfl : x = p := hc
  fin_cases j <;> simp

/-- The eight corners of a unit cube of `ℤ³` carry sixteen qubits. -/
theorem card_qubit_cube :
    Nat.card {q : Qubit ℤ // ∀ i, q.1 i ∈ Finset.Icc 0 1} = 16 := by
  rw [Nat.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
    (p := fun x : Fin 3 → ℤ => ∀ i, x i ∈ Finset.Icc 0 1))]
  rw [Nat.card_prod, Nat.card_congr Equiv.subtypePiEquivPi, Nat.card_pi]
  simp only [Nat.card_eq_finsetCard]
  simp

end CubicCodeTest

end CubicCode

end Quantum
