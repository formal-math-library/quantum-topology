/-
Tests of the presentation of the groups of double twist knots.
-/
import Canon.Published3.Knot.DoubleTwistGroup
import Canon.Published3.Knot.TwoBridgeGroup.Sanity

/-!
# Tests of the groups of double twist knots

* `J(2, -2)` is the figure-eight knot, `J(2, 2)` the trefoil, `J(k, 0)` the unknot, and `J(1, 2 n)`
  a torus knot.
* The word stays the same when it is read from right to left with `a` and `b` exchanged, like those
  of all two-bridge knots.
* For two involutions `x` and `y`, the relation of `J(k, 2 n)` says that the order of `x y` divides
  `2 k n - 1`, the determinant of the knot.
-/

namespace Published3.DoubleTwistGroupSanity

open FreeGroup (of)
open TwoBridgeGroupSanity

variable {G : Type*} [Group G]

/-! ### The words -/

theorem doubleTwistWord_two_mul (m : ℤ) :
    doubleTwistWord (2 * m) = (of 1 * (of 0)⁻¹) ^ m * ((of 1)⁻¹ * of 0) ^ m := by
  simp [doubleTwistWord]

theorem doubleTwistWord_two_mul_add_one (m : ℤ) :
    doubleTwistWord (2 * m + 1) =
      (of 1 * (of 0)⁻¹) ^ m * (of 1 * of 0) * ((of 1)⁻¹ * of 0) ^ m := by
  rw [doubleTwistWord, if_neg (Int.not_even_two_mul_add_one m),
    show (2 * m + 1) / 2 = m by omega]

/-- The word of a band without twists is empty. -/
theorem doubleTwistWord_zero : doubleTwistWord 0 = 1 := by
  simp [doubleTwistWord]

/-- The word of a band with one half twist. -/
theorem doubleTwistWord_one : doubleTwistWord 1 = of 1 * of 0 := by
  simpa using doubleTwistWord_two_mul_add_one 0

/-- The word of a band with one half twist in the other direction. -/
theorem doubleTwistWord_neg_one : doubleTwistWord (-1) = of 0 * of 1 := by
  have h := doubleTwistWord_two_mul_add_one (-1)
  rw [zpow_neg_one, zpow_neg_one] at h
  simpa [mul_assoc] using h

/-- The word of a band with one full twist. -/
theorem doubleTwistWord_two : doubleTwistWord 2 = of 1 * (of 0)⁻¹ * ((of 1)⁻¹ * of 0) := by
  simpa using doubleTwistWord_two_mul 1

/-- The word of a band with three half twists. -/
theorem doubleTwistWord_three :
    doubleTwistWord 3 = of 1 * (of 0)⁻¹ * (of 1 * of 0) * ((of 1)⁻¹ * of 0) := by
  simpa using doubleTwistWord_two_mul_add_one 1

theorem turn_zpow (w : FreeGroup (Fin 2)) (n : ℤ) : turn (w ^ n) = turn w ^ n := by
  rw [turn, turn, map_zpow, inv_zpow]

/-- The word stays the same when it is read from right to left with `a` and `b` exchanged. -/
theorem turn_doubleTwistWord (k : ℤ) : turn (doubleTwistWord k) = doubleTwistWord k := by
  have h : ∀ v w : FreeGroup (Fin 2), turn (v * w) = turn w * turn v := fun v w => by simp [turn]
  have h1 : turn (of 1 * (of 0)⁻¹) = (of 1)⁻¹ * of 0 := rfl
  have h2 : turn ((of 1)⁻¹ * of 0) = of 1 * (of 0)⁻¹ := rfl
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [doubleTwistWord_two_mul, h, turn_zpow, turn_zpow, h1, h2]
  · rw [doubleTwistWord_two_mul_add_one, h, h, turn_zpow, turn_zpow, h1, h2, mul_assoc]
    rfl

/-! ### The relation -/

/-- The knot `J(k, 0)` is the unknot: the two meridians agree. -/
theorem twoBridgeRelation_unknot (k : ℤ) (x y : G) :
    TwoBridgeRelation (doubleTwistWord k ^ (0 : ℤ)) x y ↔ x = y := by
  rw [zpow_zero, TwoBridgeRelation, map_one, one_mul, mul_one]

/-- The knot `J(2, -2)` is the figure-eight knot. -/
theorem twoBridgeRelation_figureEight (x y : G) :
    TwoBridgeRelation (doubleTwistWord 2 ^ (-1 : ℤ)) x y ↔
      TwoBridgeRelation (twoBridgeWord 5 3) y x := by
  rw [twoBridgeRelation_figureEight_iff, doubleTwistWord_two, TwoBridgeRelation, zpow_neg_one]
  simp only [map_inv, map_mul, FreeGroup.lift_apply_of]
  simp [mul_assoc, eq_comm]

/-- The knot `J(2, 2)` is the trefoil. -/
theorem twoBridgeRelation_trefoil (x y : G) :
    TwoBridgeRelation (doubleTwistWord 2 ^ (1 : ℤ)) x y ↔ x * y * x = y * x * y := by
  rw [doubleTwistWord_two, TwoBridgeRelation, zpow_one]
  simp only [map_inv, map_mul, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show y * x⁻¹ * (y⁻¹ * x) * x = y * (x⁻¹ * (y * x))⁻¹ * x by group,
    show y * (y * x⁻¹ * (y⁻¹ * x)) = y * (y * x * y⁻¹)⁻¹ * x by group, mul_left_inj, mul_right_inj,
    inv_inj, eq_mul_inv_iff_mul_eq, mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm, mul_assoc,
    mul_assoc]

/-- The knot `J(1, 2 n)` is a torus knot. -/
theorem twoBridgeRelation_torus (n : ℤ) (x y : G) :
    TwoBridgeRelation (doubleTwistWord 1 ^ (n + 1)) x y ↔ (x * y) ^ n * x = y * (x * y) ^ n := by
  have h : (y * x) ^ (n + 1) = y * ((x * y) ^ n * x) := by
    rw [← mul_assoc, ← eq_mul_inv_iff_mul_eq.1 (conj_zpow (a := y) (b := x * y) (i := n)),
      zpow_add_one]
    group
  rw [doubleTwistWord_one, TwoBridgeRelation, map_zpow, map_mul, FreeGroup.lift_apply_of,
    FreeGroup.lift_apply_of]
  show (y * x) ^ (n + 1) * x = y * (y * x) ^ (n + 1) ↔ _
  rw [h, mul_assoc, mul_right_inj, ← mul_assoc y, mul_left_inj]

/-- The dihedral representations: for two involutions `x` and `y` the relation of `J(k, 2 n)` says
that the order of `x y` divides the determinant `2 k n - 1`. -/
theorem twoBridgeRelation_involution (k n : ℤ) {x y : G} (hx : x * x = 1) (hy : y * y = 1) :
    TwoBridgeRelation (doubleTwistWord k ^ n) x y ↔ (x * y) ^ (2 * k * n - 1) = 1 := by
  have hx' : x⁻¹ = x := inv_eq_of_mul_eq_one_left hx
  have hy' : y⁻¹ = y := inv_eq_of_mul_eq_one_left hy
  have h : FreeGroup.lift ![x, y] (doubleTwistWord k) = (y * x) ^ k := by
    rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [doubleTwistWord_two_mul]
      simp [map_zpow, hx', hy', ← zpow_add, two_mul]
    · rw [doubleTwistWord_two_mul_add_one]
      simp only [map_mul, map_zpow, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
        Matrix.cons_val_one, hx', hy']
      rw [← zpow_add_one, ← zpow_add, show m + 1 + m = 2 * m + 1 by ring]
  have h1 : y * (y * x) ^ (k * n) = (x * y) ^ (k * n) * y := by
    have h2 := conj_zpow (a := y) (b := y * x) (i := k * n)
    rw [show y * (y * x) * y⁻¹ = x * y by rw [← mul_assoc, hy, one_mul, hy']] at h2
    rw [h2, inv_mul_cancel_right]
  have h3 : y * x = (x * y)⁻¹ := by rw [mul_inv_rev, hx', hy']
  rw [TwoBridgeRelation, map_zpow, h, ← zpow_mul, h1, eq_comm, ← mul_inv_eq_iff_eq_mul, hx',
    mul_assoc, h3, inv_zpow, eq_inv_iff_mul_eq_one, ← zpow_sub_one, ← zpow_add,
    show k * n - 1 + k * n = 2 * k * n - 1 by ring]

end Published3.DoubleTwistGroupSanity
