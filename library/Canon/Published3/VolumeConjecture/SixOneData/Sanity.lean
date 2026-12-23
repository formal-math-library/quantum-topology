/-
Tests of the double sum for the Kashaev invariant of the knot `6₁`.
-/
import Canon.Lemmas.Links3.KashaevInvariant.SixOne
import Canon.Lemmas.Links3.VolumeConjecture.IndexBox
import Canon.Published3.VolumeConjecture.SixOneData
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-!
# The double sum of the knot `6₁`: tests

The value of the data is the conjugate of Kashaev's sum over three indices, and at `N = 2` it is the
determinant `9` of the knot.

## Main results

* `Published3.RootSum.value_sixOne`: the double sum.
* `Published3.RootSum.value_sixOne_eq_conj`: it is the conjugate of Kashaev's triple sum.
-/

namespace Published3.RootSum

open ComplexConjugate Finset Matrix

variable {K : Type*} [Field K]

/-- The value of the data as a double sum. -/
theorem value_sixOne (N : ℕ) (q : K) :
    sixOne.value N q = ∑ n ∈ range N, ∑ k ∈ range (n + 1),
      qPochhammerSelf q n * qPochhammerSelf q⁻¹ n *
        (qPochhammerSelf q n / (qPochhammerSelf q k * qPochhammerSelf q (n - k)) *
          q⁻¹ ^ (k * (n + 1))) := by
  rw [value, sum_filter, sum_box_two, show sixOne.level = 0 from rfl, zpow_zero, one_mul]
  refine sum_congr rfl fun n hn => ?_
  have hn := mem_range.1 hn
  rw [← inter_eq_right.2 (range_subset_range.2 (Nat.succ_le_of_lt hn)), ← sum_ite_mem]
  refine sum_congr rfl fun k hk => ?_
  by_cases hkn : k < n + 1
  · rw [if_pos (mem_range.2 hkn), if_pos (by simp [sixOne, Fin.forall_fin_succ]; omega)]
    have h : ![(n : ℤ), k] ⬝ᵥ !![0, -1; 0, 0] *ᵥ ![(n : ℤ), k] + ![0, -1] ⬝ᵥ ![(n : ℤ), k] =
        -((k * (n + 1) : ℕ) : ℤ) := by
      simp [mulVec, dotProduct]
      ring
    have h' : ((n : ℤ) + -k).toNat = n - k := by omega
    simp only [term, sixOne, h, zpow_neg, zpow_natCast]
    simp [Fin.prod_univ_four, h']
    ring
  · rw [if_neg (mt mem_range.1 hkn), if_neg fun h => hkn ?_]
    have := h 3
    simp [sixOne] at this
    omega

/-- At `q = exp (2πi / N)` the value is the complex conjugate of Kashaev's sum over three indices,
the value of his invariant for the mirror image of the knot. -/
theorem value_sixOne_eq_conj (N : ℕ) :
    sixOne.value N (Complex.expPrimitiveRoot N) = conj (KashaevInvariant.sixOne N) := by
  rw [value_sixOne, KashaevInvariant.conj_sixOne]
  refine sum_congr rfl fun n hn => sum_congr rfl fun k _ => ?_
  have hN : N ≠ 0 := by have := mem_range.1 hn; omega
  have h := KashaevInvariant.conj_qPochhammerSelf
    ((KashaevInvariant.isPrimitiveRoot_expPrimitiveRoot hN).norm'_eq_one hN) n
  rw [← h, Complex.mul_conj', inv_pow, mul_assoc]

/-- At `N = 2` the value is the determinant `9` of the knot. -/
theorem value_sixOne_two : sixOne.value 2 (-1 : ℚ) = 9 := by
  decide +kernel

/-- The value at the cube root of unity `2` of the field with `7` elements. -/
theorem value_sixOne_three :
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩; sixOne.value 3 (2 : ZMod 7) = 6 := by
  decide +kernel

end Published3.RootSum
