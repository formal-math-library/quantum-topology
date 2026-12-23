/-
Tests for the peripheral elements of the group of the thrice-punctured sphere.
-/
import Canon.Published3.Hyperbolic.ThricePuncturedSphere
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

/-!
# Tests for the peripheral elements of the group of the thrice-punctured sphere

* The loops around the three punctures, and their inverses and powers, are peripheral, and so are
  the conjugates and the powers of every peripheral element (`isPeripheral_loop`,
  `isPeripheral_of_isConj`, `isPeripheral_zpow`); the loop around the third puncture may be read
  from either side (`isPeripheral_mul_swap`).
* The holonomy of the complete hyperbolic structure sends `x` to `z ↦ z + 2` and `y` to
  `z ↦ z / (1 - 2 z)`.  The image of a peripheral element has trace `2` or `-2`
  (`trace_sq`), as parabolic matrices have.
* The words `x y⁻¹`, `x² y` and the commutator of `x` and `y` are not peripheral: the traces are
  `6`, `-6` and `18` (`not_isPeripheral_mul_inv`, `not_isPeripheral_sq_mul`,
  `not_isPeripheral_commutator`).
-/

namespace Published3.ThricePuncturedSphere.Sanity

open MatrixGroups

/-- The first letter. -/
abbrev x : FreeGroup (Fin 2) := FreeGroup.of 0

/-- The second letter. -/
abbrev y : FreeGroup (Fin 2) := FreeGroup.of 1

/-- The loops around the punctures are peripheral. -/
theorem isPeripheral_loop (i : Fin 3) : IsPeripheral (loop i) :=
  ⟨i, 1, by rw [zpow_one]⟩

/-- The trivial element is peripheral. -/
theorem isPeripheral_one : IsPeripheral 1 :=
  ⟨0, 0, by rw [zpow_zero]⟩

/-- The conjugates of a peripheral element are peripheral. -/
theorem isPeripheral_of_isConj {v w : FreeGroup (Fin 2)}
    (h : IsPeripheral v) (hvw : IsConj v w) : IsPeripheral w := by
  obtain ⟨i, n, hn⟩ := h
  exact ⟨i, n, hn.trans hvw⟩

/-- The powers of a peripheral element, its inverse among them, are peripheral. -/
theorem isPeripheral_zpow {w : FreeGroup (Fin 2)}
    (h : IsPeripheral w) (m : ℤ) : IsPeripheral (w ^ m) := by
  obtain ⟨i, n, hn⟩ := h
  obtain ⟨c, rfl⟩ := isConj_iff.mp hn
  exact ⟨i, n * m, isConj_iff.mpr ⟨c, by rw [conj_zpow, zpow_mul]⟩⟩

/-- The loop `y x` around the third puncture is peripheral. -/
theorem isPeripheral_mul_swap : IsPeripheral (y * x) :=
  isPeripheral_of_isConj (isPeripheral_loop 2) (isConj_iff.mpr ⟨x⁻¹, by simp [loop]⟩)

/-- The holonomy of the complete hyperbolic structure of the thrice-punctured sphere, lifted to
integer matrices: `x` goes to the matrix of `z ↦ z + 2` and `y` to that of `z ↦ z / (1 - 2 z)`. -/
def holonomy : FreeGroup (Fin 2) →* SL(2, ℤ) :=
  FreeGroup.lift ![⟨!![1, 2; 0, 1], by decide⟩, ⟨!![1, 0; -2, 1], by decide⟩]

/-- The trace of the holonomy of a word. -/
def holonomyTrace (w : FreeGroup (Fin 2)) : ℤ :=
  Matrix.trace (holonomy w : Matrix (Fin 2) (Fin 2) ℤ)

/-- The trace is the same for conjugate words. -/
theorem trace_eq_of_isConj {v w : FreeGroup (Fin 2)} (h : IsConj v w) :
    holonomyTrace v = holonomyTrace w := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  rw [holonomyTrace, holonomyTrace, map_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul, ← map_mul, ← mul_assoc,
    inv_mul_cancel, one_mul]

/-- The trace of the inverse of a word. -/
theorem trace_inv (w : FreeGroup (Fin 2)) : holonomyTrace w⁻¹ = holonomyTrace w := by
  rw [holonomyTrace, holonomyTrace, map_inv, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two]
  simp [Matrix.trace_fin_two, add_comm]

/-- The powers of a matrix `e + m` with `m ^ 2 = 0`, for a number `e`, are of the same kind. -/
theorem exists_pow_eq {e : ℤ} {m : Matrix (Fin 2) (Fin 2) ℤ} (hm : m * m = 0) (n : ℕ) :
    ∃ k : ℤ, (e • 1 + m) ^ n = e ^ n • 1 + k • m := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨e ^ n + k * e, ?_⟩
    rw [pow_succ, hk, add_mul, mul_add, mul_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      smul_mul_assoc, hm, one_mul, one_mul, mul_smul_comm, mul_one]
    module

/-- The holonomy of a peripheral element has trace `2` or `-2`. -/
theorem trace_sq {w : FreeGroup (Fin 2)} (h : IsPeripheral w) : holonomyTrace w ^ 2 = 4 := by
  obtain ⟨i, n, hn⟩ := h
  rw [← trace_eq_of_isConj hn]
  -- the holonomy of each loop is `1` or `-1` up to a matrix of square and trace zero
  obtain ⟨e, m, he, hm, hm', hi⟩ : ∃ (e : ℤ) (m : Matrix (Fin 2) (Fin 2) ℤ), e ^ 2 = 1 ∧
      m * m = 0 ∧ m.trace = 0 ∧ (holonomy (loop i) : Matrix (Fin 2) (Fin 2) ℤ) = e • 1 + m := by
    fin_cases i
    · exact ⟨1, !![0, 2; 0, 0], by decide, by decide, by decide, by
        simp [holonomy, loop]; decide⟩
    · exact ⟨1, !![0, 0; -2, 0], by decide, by decide, by decide, by
        simp [holonomy, loop]; decide⟩
    · exact ⟨-1, !![-2, 2; -2, 2], by decide, by decide, by decide, by
        simp [holonomy, loop]; decide⟩
  have key : ∀ n : ℕ, holonomyTrace (loop i ^ n) ^ 2 = 4 := by
    intro n
    obtain ⟨k, hk⟩ := exists_pow_eq (e := e) hm n
    rw [holonomyTrace, map_pow, Matrix.SpecialLinearGroup.coe_pow, hi, hk, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, hm', Matrix.trace_one]
    have : (e ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, he, one_pow]
    simp only [smul_eq_mul, Fintype.card_fin]
    linear_combination 4 * this
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact key n
  · rw [zpow_neg, zpow_natCast, trace_inv]; exact key n

/-- The traces of three words. -/
theorem trace_words : holonomyTrace (x * y⁻¹) = 6 ∧
    holonomyTrace (x ^ 2 * y) = -6 ∧ holonomyTrace (x * y * x⁻¹ * y⁻¹) = 18 := by
  decide

/-- The word `x y⁻¹` is not peripheral. -/
theorem not_isPeripheral_mul_inv : ¬ IsPeripheral (x * y⁻¹) := fun h =>
  absurd (trace_sq h) (by rw [trace_words.1]; decide)

/-- The word `x² y` is not peripheral. -/
theorem not_isPeripheral_sq_mul : ¬ IsPeripheral (x ^ 2 * y) := fun h =>
  absurd (trace_sq h) (by rw [trace_words.2.1]; decide)

/-- The commutator of `x` and `y` is not peripheral. -/
theorem not_isPeripheral_commutator : ¬ IsPeripheral (x * y * x⁻¹ * y⁻¹) := fun h =>
  absurd (trace_sq h) (by rw [trace_words.2.2]; decide)

end Published3.ThricePuncturedSphere.Sanity
