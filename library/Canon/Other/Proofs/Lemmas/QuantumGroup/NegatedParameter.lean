import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Mathlib.Data.Nat.Choose.Basic

/-!
# Quantum integers at the negated parameter

Passing from `q` to `-q` multiplies `[n]` by `(-1)^(n-1)` and `[n]!` by `(-1)^(n (n-1)/2)`.

## Main results

* `Canon.qInt_neg_unit`
* `Canon.qFactorial_neg_unit`
-/

open Finset

namespace Canon

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- `qInt (-q)` at a natural number is `qInt q` up to sign. -/
theorem qInt_neg_unit (N : ℕ) : qInt (-q) (N : ℤ) = (-1) ^ (N - 1) * qInt q (N : ℤ) := by
  simp only [qInt, Nat.cast_nonneg, if_true, Int.natAbs_natCast, qNat, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hN : 1 ≤ N := by have := mem_range.1 hj; omega
  rw [show -q = -1 * q by rw [neg_one_mul], mul_zpow, Units.val_mul,
    zpow_sub (-1 : Rˣ), zpow_mul (-1 : Rˣ) 2, show ((-1 : Rˣ) ^ (2 : ℤ)) = 1 by simp, one_zpow,
    inv_one, mul_one, show (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) by omega, zpow_natCast,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- `qFactorial (-q)` is `qFactorial q` up to sign. -/
theorem qFactorial_neg_unit (n : ℕ) :
    qFactorial (-q) n = (-1) ^ n.choose 2 * qFactorial q n := by
  induction n with
  | zero => simp [qFactorial]
  | succ n ih =>
    rw [qFactorial, prod_range_succ, ← qFactorial, ih, qInt_neg_unit, qFactorial,
      qFactorial, prod_range_succ, Nat.choose_succ_succ' n 1, Nat.choose_one_right, pow_add,
      Nat.add_sub_cancel]
    ring

end Canon
