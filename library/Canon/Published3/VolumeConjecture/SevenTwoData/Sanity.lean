import Canon.Lemmas.Links3.VolumeConjecture.IndexBox
import Canon.Published3.VolumeConjecture.SevenTwoData
import Canon.Published3.VolumeConjecture.StationaryPoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The triple sum of the knot `7₂`: tests

At `N = 2` the value of the data is the value `-11` of the Alexander polynomial of the knot at `-1`.
The stationary points of the sum are given by the roots of a polynomial of degree five.

## Main results

* `Published3.RootSum.value_sevenTwo`: the triple sum.
* `Published3.RootSum.value_sevenTwo_two`, `Published3.RootSum.value_sevenTwo_three`: values.
* `Published3.RootSum.isStationary_sevenTwo`: the stationary points.
-/

namespace Published3.RootSum

open Finset Matrix

variable {K : Type*} [Field K]

/-- The value of the data is a triple sum. -/
theorem value_sevenTwo (N : ℕ) (q : K) :
    sevenTwo.value N q = ∑ n ∈ range N, ∑ s ∈ range (n + 1), ∑ t ∈ range (s + 1),
      q ^ (n + s * (s + 1) + t * (t + 1)) * qPochhammerSelf q n ^ 3 /
        (qPochhammerSelf q (n - s) * qPochhammerSelf q (s - t) * qPochhammerSelf q t) := by
  rw [value, sum_filter, sum_box_three, show sevenTwo.level = 0 from rfl, zpow_zero, one_mul]
  refine sum_congr rfl fun n hn => ?_
  have hn := mem_range.1 hn
  rw [← inter_eq_right.2 (range_subset_range.2 (Nat.succ_le_of_lt hn)), ← sum_ite_mem]
  refine sum_congr rfl fun s hs => ?_
  have hs := mem_range.1 hs
  by_cases hsn : s < n + 1
  · rw [if_pos (mem_range.2 hsn), ← inter_eq_right.2 (range_subset_range.2 (Nat.succ_le_of_lt hs)),
      ← sum_ite_mem]
    refine sum_congr rfl fun t ht => ?_
    have ht := mem_range.1 ht
    by_cases hts : t < s + 1
    · rw [if_pos (mem_range.2 hts), if_pos (by simp [sevenTwo, Fin.forall_fin_succ]; omega)]
      have h : ((n : ℤ) + -s).toNat = n - s := by omega
      have h' : ((s : ℤ) + -t).toNat = s - t := by omega
      have h2 : ![(n : ℤ), s, t] ⬝ᵥ sevenTwo.quadratic *ᵥ ![(n : ℤ), s, t] +
          sevenTwo.linear ⬝ᵥ ![(n : ℤ), s, t] = ((n + s * (s + 1) + t * (t + 1) : ℕ) : ℤ) := by
        simp [sevenTwo, mulVec, dotProduct, Fin.sum_univ_succ]
        ring
      rw [term, h2, zpow_natCast]
      simp [sevenTwo, Fin.prod_univ_succ, h, h']
      ring
    · rw [if_neg (mt mem_range.1 hts), if_neg fun h => hts ?_]
      have := h 3
      simp [sevenTwo] at this
      omega
  · rw [if_neg (mt mem_range.1 hsn)]
    refine sum_eq_zero fun t _ => if_neg fun h => hsn ?_
    have := h 1
    simp [sevenTwo] at this
    omega

/-- At `N = 2` the value is `-11`, up to the sign the determinant of the knot. -/
theorem value_sevenTwo_two : sevenTwo.value 2 (-1 : ℚ) = -11 := by
  decide +kernel

/-- At the cube root of unity `2` of the field with `7` elements the value is `-35 - 18 * 2`. -/
theorem value_sevenTwo_three :
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩;
    sevenTwo.value 3 (2 : ZMod 7) = -35 - 18 * 2 := by
  decide +kernel

/-- The stationary points `x`, `y`, `z` of the sum: `z` is a root of a polynomial of degree five,
and `x` and `y` are rational functions of `z`. -/
theorem isStationary_sevenTwo [CharZero K] (x y z : K) : sevenTwo.IsStationary ![x, y, z] ↔
    y * z = z ^ 2 + z - 1 ∧ x * (y * z) = z ^ 3 + 2 * z ^ 2 - z - 1 ∧
      z ^ 5 + 2 * z ^ 4 - 2 * z ^ 3 - 3 * z ^ 2 + 2 * z - 1 = 0 := by
  simp only [IsStationary, sevenTwo]
  simp [Fin.forall_fin_succ, Fin.prod_univ_succ]
  have hya (hy : y ≠ 0) : y * (1 - x * y⁻¹) = y - x := by field_simp
  have hzb (hz : z ≠ 0) : z * (1 - y * z⁻¹) = z - y := by field_simp
  set a := 1 - x * y⁻¹
  set b := 1 - y * z⁻¹
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, h1, h2, h3⟩
    replace hya := hya hy
    replace hzb := hzb hz
    have ha : a ≠ 0 := fun h => by simp [h] at h1
    have hb : b ≠ 0 := fun h => by simp [h] at h2
    have hc : 1 - z ≠ 0 := fun h => by simp [h] at h3
    field_simp at h1 h2 h3
    have hD : y * z = z ^ 2 + z - 1 := by linear_combination z * hzb - h3
    have hE : x * (y * z) = z ^ 3 + 2 * z ^ 2 - z - 1 := by
      linear_combination (y * z) * hya - z * h2 - hzb + (y + z + 1) * hD
    refine ⟨hD, hE, ?_⟩
    have hD0 : y * z ≠ 0 := mul_ne_zero hy hz
    have h4 : (y * z) ^ 2 * a = 1 - z := by linear_combination z ^ 2 * h2 + h3
    have h5 : (y * z * (1 - x)) ^ 3 = y * z * (1 - z) := by
      linear_combination (y * z) ^ 3 * h1 + (y * z) * h4
    have h6 : y * z * (1 - x) = -z ^ 3 - z ^ 2 + 2 * z := by linear_combination hD - hE
    rw [h6, hD] at h5
    have h7 : (1 - z) * (x * (y * z)) ≠ 0 := mul_ne_zero hc (mul_ne_zero hx hD0)
    refine (mul_eq_zero.1 (show (1 - z) * (x * (y * z)) * _ = 0 from ?_)).resolve_left h7
    rw [hE]
    linear_combination h5
  · rintro ⟨hD, hE, hQ⟩
    have hz : z ≠ 0 := by
      rintro rfl
      simp at hQ
    have hc : 1 - z ≠ 0 := fun h => by
      obtain rfl : z = 1 := by linear_combination -h
      norm_num at hQ
    have hD0 : y * z ≠ 0 := fun h => one_ne_zero (α := K) (by
      linear_combination (z ^ 3 + z ^ 2 - 2 * z) * (h - hD) - hQ)
    have hy : y ≠ 0 := left_ne_zero_of_mul hD0
    have hx : x ≠ 0 := by
      rintro rfl
      rw [zero_mul] at hE
      have h2 : z = 2 := by linear_combination hQ + (z ^ 2 - 1) * hE
      subst h2
      norm_num at hE
    replace hya := hya hy
    replace hzb := hzb hz
    have h3 : z ^ 2 * b = 1 - z := by linear_combination z * hzb - hD
    have h4 : (y * z) ^ 2 * a = 1 - z := by
      linear_combination (y * z ^ 2) * hya + (y * z + z ^ 2 + z - 1) * hD - z * hE
    have ha : a ≠ 0 := fun h => hc (by rw [← h4, h, mul_zero])
    have hb : b ≠ 0 := fun h => hc (by rw [← h3, h, mul_zero])
    have h6 : y * z * (1 - x) = -z ^ 3 - z ^ 2 + 2 * z := by linear_combination hD - hE
    have h5 : (y * z * (1 - x)) ^ 3 = y * z * (1 - z) := by
      rw [h6, hD]
      linear_combination (1 - z) * (z ^ 3 + 2 * z ^ 2 - z - 1) * hQ
    have h1 : (1 - x) ^ 3 = a := mul_left_cancel₀ (pow_ne_zero 3 hD0) (by
      linear_combination h5 - y * z * h4)
    have h2 : y ^ 2 * a = b := mul_left_cancel₀ (pow_ne_zero 2 hz) (by linear_combination h4 - h3)
    refine ⟨⟨hx, hy, hz⟩, ?_, ?_, ?_⟩
    · rw [h1, mul_inv_cancel₀ ha]
    · rw [← mul_assoc, h2, mul_inv_cancel₀ hb]
    · rw [mul_left_comm, h3, inv_mul_cancel₀ hc]

end Published3.RootSum
