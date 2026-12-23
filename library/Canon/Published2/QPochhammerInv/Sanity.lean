import Canon.Lemmas.Links2.QPochhammerInv
import Canon.Published2.QPochhammerInv
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.NormNum

/-!
# Tests of the reciprocal q-Pochhammer symbol

* In the integer Laurent series in `q`: the inverse of `(q)_n` for `n ≥ 0`, the series
  `1 / (q)_1 = 1 + q + q ^ 2 + ⋯` and `1 / (q)_2`, and the recursion
  `(1 - q ^ n) / (q)_n = 1 / (q)_(n - 1)`, which holds at every integer because of the value `0` at
  the negative ones.
* With it the terms of the tetrahedron index need no case distinction.
* Values at numbers, and the value `0` where the symbol has no inverse.
-/

namespace Published2.QPochhammerInvSanity

open HahnSeries

private theorem self_succ {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    qPochhammerSelf x (n + 1) = qPochhammerSelf x n * (1 - x ^ (n + 1)) :=
  Finset.prod_Icc_succ_top (by lia) _

private theorem isUnit_self (n : ℕ) : IsUnit (qPochhammerSelf (single 1 1 : LaurentSeries ℤ) n) := by
  have h : IsUnit (qPochhammerSelf (PowerSeries.X : PowerSeries ℤ) n) := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    induction n with
    | zero => simp [qPochhammerSelf]
    | succ n ih => simpa [self_succ] using ih
  have h1 := h.map (ofPowerSeries ℤ ℤ)
  simpa [qPochhammerSelf, map_prod] using h1

private theorem inv_mul (n : ℕ) : qPochhammerInv (single 1 1 : LaurentSeries ℤ) n *
    qPochhammerSelf (single 1 1) n = 1 :=
  Ring.inverse_mul_cancel _ (isUnit_self n)

/-- In the integer Laurent series the value is the inverse of `(q)_n = (1 - q) ⋯ (1 - q ^ n)`. -/
theorem mul_prod (n : ℕ) : qPochhammerInv (single 1 1 : LaurentSeries ℤ) n *
    ∏ i ∈ Finset.range n, (1 - single ((i : ℤ) + 1) 1) = 1 := by
  refine Eq.trans (congrArg _ ?_) (inv_mul n)
  induction n with
  | zero => simp [qPochhammerSelf]
  | succ n ih => rw [Finset.prod_range_succ, ih, self_succ]; simp

/-- The value at a negative integer is `0`. -/
theorem neg_eq_zero (n : ℕ) : qPochhammerInv (single 1 1 : LaurentSeries ℤ) (-(n + 1)) = 0 :=
  qPochhammerInv_of_neg _ (by lia)

/-- The recursion, at every integer. -/
theorem one_sub_mul (n : ℤ) : (1 - single n 1) * qPochhammerInv (single 1 1 : LaurentSeries ℤ) n =
    qPochhammerInv (single 1 1) (n - 1) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [qPochhammerInv_of_neg _ hn, qPochhammerInv_of_neg _ (by lia), mul_zero]
  lift n to ℕ using hn
  cases n with
  | zero => rw [qPochhammerInv_of_neg _ (n := ((0 : ℕ) : ℤ) - 1) (by lia)]; simp
  | succ n =>
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = n by lia]
    refine (isUnit_self n).mul_left_injective ?_
    dsimp only
    refine Eq.trans ?_ (inv_mul n).symm
    refine Eq.trans ?_ (inv_mul (n + 1))
    rw [self_succ, single_pow, one_pow, nsmul_eq_mul, mul_one]
    ring

/-- The geometric series `1 / (q)_1 = 1 + q + q ^ 2 + ⋯`. -/
theorem one_eq : qPochhammerInv (single 1 1 : LaurentSeries ℤ) 1 =
    (PowerSeries.mk 1 : PowerSeries ℤ) := by
  refine qPochhammerInv_eq_of_mul_eq_one (n := 1) ?_
  have h := congrArg (ofPowerSeries ℤ ℤ) (PowerSeries.mk_one_mul_one_sub_eq_one ℤ)
  rw [map_mul, map_one, mul_comm] at h
  rw [← h]
  simp [qPochhammerSelf]

/-- The coefficient of `q ^ d` in `1 / (q)_2` is the number `⌊d / 2⌋ + 1` of partitions of `d` with
at most two parts. -/
theorem two_eq : qPochhammerInv (single 1 1 : LaurentSeries ℤ) 2 =
    (PowerSeries.mk fun d => ((d / 2 + 1 : ℕ) : ℤ) : PowerSeries ℤ) := by
  refine qPochhammerInv_eq_of_mul_eq_one (n := 2) ?_
  have h : (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) *
      (PowerSeries.mk fun d => ((d / 2 + 1 : ℕ) : ℤ)) = 1 := by
    have h2 : (1 - PowerSeries.X ^ 2) * (PowerSeries.mk fun d => ((d / 2 + 1 : ℕ) : ℤ)) =
        PowerSeries.mk 1 := by
      ext d
      rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk, Pi.one_apply]
      split_ifs <;> lia
    rw [mul_assoc, h2, mul_comm]
    exact PowerSeries.mk_one_mul_one_sub_eq_one ℤ
  have h1 := congrArg (ofPowerSeries ℤ ℤ) h
  rw [map_mul, map_one] at h1
  rw [← h1]
  simp [qPochhammerSelf, Finset.prod_Icc_succ_top]

/-- The `n`-th term of the tetrahedron index, with no case distinction. -/
theorem tetrahedronIndex_term (m e : ℤ) (n : ℕ) : ThreeDIndex.term m e n =
    single (ThreeDIndex.exponent m e n) ((-1) ^ n) * (qPochhammerInv (single 2 1) n *
      qPochhammerInv (single 2 1) (n + e)) := by
  rw [ThreeDIndex.term]
  split_ifs with h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    rw [hk, Int.toNat_natCast, qPochhammerInv_single_two, qPochhammerInv_single_two]
    simp
  · rw [qPochhammerInv_of_neg _ (n := n + e) (by lia), mul_zero, mul_zero]

/-- A value at a number: `1 / (2)_2 = 1 / ((1 - 2) (1 - 4))`. -/
theorem rat_two : qPochhammerInv (2 : ℚ) 2 = 1 / 3 :=
  qPochhammerInv_eq_of_mul_eq_one (n := 2) (by
    norm_num [qPochhammerSelf, Finset.prod_Icc_succ_top])

/-- At a root of unity the symbol has no inverse, and the value is `0`. -/
theorem neg_one_two : qPochhammerInv (-1 : ℂ) 2 = 0 := by
  refine Ring.inverse_non_unit _ ?_
  norm_num [qPochhammerSelf, Finset.prod_Icc_succ_top]

end Published2.QPochhammerInvSanity
