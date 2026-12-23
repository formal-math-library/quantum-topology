import Canon.Published3.QuantumGroup.QIntNeZeroBelow
import Canon.QuantumGroup.QNumber.Sanity
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests of the nonzero quantum integers below a level

* The parameter of the Turaev–Viro state sum of level `r`, for which `v ^ 2` is a primitive `r`-th
  root of unity, satisfies the condition at the level `r` and at no higher level
  (`below_iff_of_isPrimitiveRoot`); the numbers `exp (π i / r)` are of this kind (`exp_below`).
* In general the condition says that the quantum factorial of `r - 1` is not zero
  (`below_iff_qFactorial`), and for `v ^ 2 ≠ 1` that the first `r - 1` powers of `v ^ 2` differ from
  one (`below_iff_pow`).
* Values: it always holds at the level two (`below_two`), it says `v ^ 2 ≠ -1` at the level three
  (`below_three_iff`), and at `v = 1` that the numbers below `r` are nonzero in the field
  (`below_one_iff`), which fails in characteristic two (`not_below_one`).
-/

namespace Published3

namespace QIntNeZeroBelowSanity

open QuantumGroup

variable {k : Type*} [Field k] {v : kˣ} {r s : ℕ}

/-- The condition at a level implies the condition at each lower level. -/
theorem below_mono (h : QIntNeZeroBelow v r) (hs : s ≤ r) : QIntNeZeroBelow v s :=
  fun n hn hns => h n hn (hns.trans_le hs)

/-- At the level two the condition always holds, since the quantum integer of one is one. -/
theorem below_two (v : kˣ) : QIntNeZeroBelow v 2 := by
  intro n hn hn'
  obtain rfl : n = 1 := by omega
  rw [Nat.cast_one, qInt_one_eq]
  exact one_ne_zero

/-- At the level three the condition says that the square of the parameter is not `-1`. -/
theorem below_three_iff : QIntNeZeroBelow v 3 ↔ (v : k) ^ 2 ≠ -1 := by
  have h2 : QuantumGroup.qInt v ((2 : ℕ) : ℤ) = 0 ↔ (v : k) ^ 2 = -1 := by
    have hv : (v : k) ≠ 0 := v.ne_zero
    rw [Nat.cast_ofNat, qInt_two_eq, Units.val_inv_eq_inv_val, ← mul_right_inj' hv, mul_zero,
      mul_add, mul_inv_cancel₀ hv, ← pow_two, eq_neg_iff_add_eq_zero]
  refine ⟨fun h => h2.not.1 (h 2 (by norm_num) (by norm_num)), fun h n hn hn' => ?_⟩
  obtain rfl | rfl : n = 1 ∨ n = 2 := by omega
  · exact below_two v 1 le_rfl (by norm_num)
  · exact h2.not.2 h

/-- The condition at the level `r` says that the quantum factorial of `r - 1` is not zero. -/
theorem below_iff_qFactorial : QIntNeZeroBelow v (r + 1) ↔ QuantumGroup.qFactorial v r ≠ 0 := by
  rw [QuantumGroup.qFactorial, Finset.prod_ne_zero_iff]
  constructor
  · intro h n hn
    exact_mod_cast h (n + 1) (by omega) (by have := Finset.mem_range.1 hn; omega)
  · intro h n hn hn'
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact_mod_cast h m (Finset.mem_range.2 (by omega))

/-- At the parameter one the condition says that the numbers below `r` are nonzero in the field. -/
theorem below_one_iff :
    QIntNeZeroBelow (1 : kˣ) r ↔ ∀ n : ℕ, 1 ≤ n → n < r → (n : k) ≠ 0 := by
  simp only [QIntNeZeroBelow, qInt_one_unit_eq, Int.cast_natCast]

/-- When the square of the parameter is not one, the condition at the level `r` says that none of
its first `r - 1` powers is one. -/
theorem below_iff_pow (hv : (v : k) ^ 2 ≠ 1) :
    QIntNeZeroBelow v r ↔ ∀ n : ℕ, 1 ≤ n → n < r → ((v : k) ^ 2) ^ n ≠ 1 := by
  have h0 : (v : k) - (v : k)⁻¹ ≠ 0 := fun h => hv <| by
    rw [pow_two]
    nth_rw 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ v.ne_zero
  refine forall_congr' fun n => imp_congr_right fun _ => imp_congr_right fun _ => not_congr ?_
  rw [qInt_eq_zero_iff_zpow_eq_one v h0, ← Units.val_inj, ← pow_mul, Units.val_one,
    Units.val_zpow_eq_zpow_val]
  norm_cast

/-- When the square of the parameter is a primitive root of unity of order `r ≥ 2`, the condition
holds at the level `r` and at no higher level. -/
theorem below_iff_of_isPrimitiveRoot (hr : 2 ≤ r) (h : IsPrimitiveRoot ((v : k) ^ 2) r) :
    QIntNeZeroBelow v s ↔ s ≤ r := by
  rw [below_iff_pow (h.ne_one (by omega))]
  refine ⟨fun hs => ?_, fun hs n hn hns => h.pow_ne_one_of_pos_of_lt (by omega) (by omega)⟩
  by_contra hlt
  exact hs r (by omega) (by omega) h.pow_eq_one

/-- The complex number `exp (π i / r)` satisfies the condition at the level `r ≥ 2`, and at no
higher level. -/
theorem exp_below (hr : 2 ≤ r) :
    QIntNeZeroBelow (Units.mk0 (Complex.exp (Real.pi * Complex.I / r)) (Complex.exp_ne_zero _)) s ↔
      s ≤ r := by
  refine below_iff_of_isPrimitiveRoot hr ?_
  have h := Complex.isPrimitiveRoot_exp r (by omega)
  rwa [Units.val_mk0, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Real.pi * Complex.I / r) =
    2 * Real.pi * Complex.I / r by push_cast; ring]

/-- In characteristic two the parameter one fails the condition at the level three, since its
quantum integer of two is `1 + 1 = 0`. -/
theorem not_below_one : ¬ QIntNeZeroBelow (1 : (ZMod 2)ˣ) 3 :=
  fun h => below_one_iff.1 h 2 (by norm_num) (by norm_num) (by decide)

end QIntNeZeroBelowSanity

end Published3
