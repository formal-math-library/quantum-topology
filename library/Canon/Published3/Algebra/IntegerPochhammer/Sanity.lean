/-
Tests for the q-Pochhammer symbol with an integer as subscript.
-/
import Canon.Lemmas.Links3.Algebra.ReciprocalPochhammer
import Canon.Published3.Algebra.IntegerPochhammer
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the `q`-Pochhammer symbol with an integer as subscript

For natural subscripts it is the symbol of the library. The recursion and the reflection that define
it for negative subscripts hold for all integers, and some values are computed. The inverse of `(x;
x)_n` is the reciprocal symbol `1 / (x)_n`.
-/

namespace Published3

namespace IntegerPochhammerSanity

variable {K : Type*} [Field K] {x q : K}

/-- Link. For a natural number it is the finite product of the library. -/
theorem qPochhammerInt_natCast (n : ℕ) : qPochhammerInt x q n = Ring.qPochhammer x q n := rfl

/-- Value. The symbol for a negative subscript is the reciprocal of a product. -/
theorem qPochhammerInt_neg (hq : q ≠ 0) (n : ℕ) :
    qPochhammerInt x q (-n) = (∏ j ∈ Finset.range n, (1 - x * q ^ (-(j + 1) : ℤ)))⁻¹ := by
  cases n with
  | zero => simp [qPochhammerInt, Ring.qPochhammer]
  | succ m =>
    have h : (-((m + 1 : ℕ) : ℤ)) = Int.negSucc m := rfl
    rw [h]
    change (∏ j ∈ Finset.range (m + 1), (1 - x * q ^ (-(m + 1 : ℤ)) * q ^ j))⁻¹ = _
    rw [← Finset.prod_range_reflect]
    refine congrArg _ (Finset.prod_congr rfl fun j hj => ?_)
    have hj' : j ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hq]
    congr 3
    omega

/-- Property. The reflection `(x; q)_n = 1 / (x q ^ n; q)_(-n)` holds for every integer `n`. -/
theorem qPochhammerInt_eq_inv (hq : q ≠ 0) (n : ℤ) :
    qPochhammerInt x q n = (qPochhammerInt (x * q ^ n) q (-n))⁻¹ := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, qPochhammerInt_neg hq, inv_inv, qPochhammerInt_natCast,
      Ring.qPochhammer, ← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hq]
    congr 3
    omega
  | negSucc m => rfl

/-- Property. The symbol is multiplied by `1 - x q ^ n` from `n` to `n + 1`, for every integer `n`
for which this factor is not zero. -/
theorem qPochhammerInt_add_one (hq : q ≠ 0) (n : ℤ) (h : 1 - x * q ^ n ≠ 0) :
    qPochhammerInt x q (n + 1) = qPochhammerInt x q n * (1 - x * q ^ n) := by
  cases n with
  | ofNat n =>
    exact (Finset.prod_range_succ (fun j => 1 - x * q ^ j) n).trans (by simp [qPochhammerInt,
      Ring.qPochhammer])
  | negSucc m =>
    have h1 : Int.negSucc m + 1 = -(m : ℤ) := by omega
    have h2 : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    have h3 : -((m + 1 : ℕ) : ℤ) = -(m + 1 : ℤ) := by omega
    rw [h2, h3] at h
    rw [h1, h2, qPochhammerInt_neg hq, qPochhammerInt_neg hq, Finset.prod_range_succ, mul_inv, h3,
      inv_mul_cancel_right₀ h]

/-- Value. `(x; q)_(-1) = 1 / (1 - x / q)`. -/
theorem qPochhammerInt_neg_one : qPochhammerInt x q (-1) = (1 - x / q)⁻¹ := by
  change (∏ j ∈ Finset.range 1, (1 - x * q ^ (-(0 + 1 : ℤ)) * q ^ j))⁻¹ = _
  simp [div_eq_mul_inv]

/-- Value. `(3; 2)_(-2) = 1 / ((1 - 3 / 2) (1 - 3 / 4)) = -8` and `(3; 2)_2 = (1 - 3) (1 - 6) = 10`.
-/
theorem qPochhammerInt_three_two :
    qPochhammerInt (3 : ℚ) 2 (-2) = -8 ∧ qPochhammerInt (3 : ℚ) 2 2 = 10 := by
  constructor
  · change (∏ j ∈ Finset.range 2, (1 - 3 * 2 ^ (-(1 + 1 : ℤ)) * 2 ^ j) : ℚ)⁻¹ = _
    norm_num [Finset.prod_range_succ]
  · change (∏ j ∈ Finset.range 2, (1 - 3 * 2 ^ j) : ℚ) = _
    norm_num [Finset.prod_range_succ]

/-- Link. The inverse of `(x; x)_n` is the reciprocal symbol, for every integer `n`. -/
theorem inv_qPochhammerInt_self (hx : x ≠ 0) (n : ℤ) :
    (qPochhammerInt x x n)⁻¹ = Published2.qPochhammerInv x n :=
  (qPochhammerInv_eq_inv hx n).symm

end IntegerPochhammerSanity

end Published3
