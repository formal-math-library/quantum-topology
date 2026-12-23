import Canon.Lemmas.Links3.VolumeConjecture.IndexBox
import Canon.Published3.VolumeConjecture.SixTwoData
import Canon.Published3.VolumeConjecture.StationaryPoint
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The triple sum of the knot `6₂`: tests

At `N = 2` the value of the data is the determinant `11` of the knot. The stationary points of the
sum are given by the roots of a polynomial of degree five.

## Main results

* `Published3.RootSum.value_sixTwo`: the triple sum.
* `Published3.RootSum.value_sixTwo_two`, `Published3.RootSum.value_sixTwo_three`: values.
* `Published3.RootSum.isStationary_sixTwo`: the stationary points.
-/

namespace Published3.RootSum

open Finset Matrix

variable {K : Type*} [Field K]

/-- The value of the data is a triple sum. -/
theorem value_sixTwo (N : ℕ) (q : K) :
    sixTwo.value N q = N * ∑ i ∈ range N, ∑ j ∈ range (i + 1), ∑ k ∈ range (N - j),
      qPochhammerSelf q i * qPochhammerSelf q (j + k) * qPochhammerSelf q⁻¹ i /
        (qPochhammerSelf q j * qPochhammerSelf q k * qPochhammerSelf q⁻¹ j *
          qPochhammerSelf q⁻¹ (i - j) * qPochhammerSelf q⁻¹ (j + k)) := by
  rw [value, sum_filter, sum_box_three, show sixTwo.level = 1 from rfl, zpow_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  rw [← inter_eq_right.2 (range_subset_range.2 (Nat.succ_le_of_lt hi)), ← sum_ite_mem]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  by_cases hji : j < i + 1
  · rw [if_pos (mem_range.2 hji), ← inter_eq_right.2 (range_subset_range.2 (Nat.sub_le N j)),
      ← sum_ite_mem]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.1 hk
    by_cases hjk : k < N - j
    · rw [if_pos (mem_range.2 hjk), if_pos (by simp [sixTwo, Fin.forall_fin_succ]; omega)]
      have h : ((i : ℤ) + -j).toNat = i - j := by omega
      have h' : ((j : ℤ) + k).toNat = j + k := by omega
      simp [term, sixTwo, Fin.prod_univ_succ, h, h']
      ring
    · rw [if_neg (mt mem_range.1 hjk), if_neg fun h => hjk ?_]
      have := h 1
      simp [sixTwo] at this
      omega
  · rw [if_neg (mt mem_range.1 hji)]
    refine sum_eq_zero fun k _ => if_neg fun h => hji ?_
    have := h 6
    simp [sixTwo] at this
    omega

/-- At `N = 2` the value is the determinant `11` of the knot. -/
theorem value_sixTwo_two : sixTwo.value 2 (-1 : ℚ) = 11 := by
  decide +kernel

/-- At the cube root of unity `2` of the field with `7` elements the value is `29 - 19 * 2`. -/
theorem value_sixTwo_three :
    haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩; sixTwo.value 3 (2 : ZMod 7) = 29 - 19 * 2 := by
  decide +kernel

/-- The stationary points `x`, `y`, `z` of the sum: `x` is a root of a polynomial of degree five,
and `y` and `z` are rational functions of `x`. -/
theorem isStationary_sixTwo (x y z : K) : sixTwo.IsStationary ![x, y, z] ↔
    y = x ^ 2 - x + 1 ∧ z * (1 - y) = 1 ∧
      x ^ 5 - 2 * x ^ 4 + 2 * x ^ 3 - 3 * x ^ 2 + 2 * x - 1 = 0 := by
  have key (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) : 1 - x⁻¹ = (x - 1) / x ∧
      1 - x⁻¹ * y = (x - y) / x ∧ 1 - y⁻¹ = (y - 1) / y ∧
      1 - y⁻¹ * z⁻¹ = (y * z - 1) / (y * z) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  simp only [IsStationary, sixTwo]
  simp [Fin.forall_fin_succ, Fin.prod_univ_succ]
  constructor
  · rintro ⟨⟨hx, hy, hz⟩, h1, h2, h3⟩
    obtain ⟨e1, e2, e3, e4⟩ := key hx hy hz
    rw [e1, e2] at h1
    rw [e2, e3, e4] at h2
    rw [e4] at h3
    have hxy : x - y ≠ 0 := fun h => by simp [h] at h1
    have hyz : y * z - 1 ≠ 0 := fun h => by simp [h] at h3
    have hz1 : 1 - z ≠ 0 := fun h => by simp [h] at h3
    have hy1 : y - 1 ≠ 0 := fun h => by simp [h] at h2
    have hy1' : 1 - y ≠ 0 := fun h => hy1 (by linear_combination -h)
    field_simp at h1 h2 h3
    have h3' : (y * z - 1) * (z * (1 - y) - 1) = 0 := by linear_combination h3
    have h4 : z * (1 - y) = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h3').resolve_left hyz)
    have h5 : y = x ^ 2 - x + 1 := by linear_combination h1
    refine ⟨h5, h4, ?_⟩
    subst h5
    have h6 : (x ^ 2 - x + 1) ^ 2 * (x - (x ^ 2 - x + 1)) * z - x * (1 - (x ^ 2 - x + 1)) ^ 2 = 0 :=
      (mul_eq_zero.1 (show ((x ^ 2 - x + 1) * z - 1) * _ = 0 by
        linear_combination -h2)).resolve_left hyz
    refine (mul_eq_zero.1 (show (x - 1) ^ 2 * _ = 0 from ?_)).resolve_left fun h =>
      hxy (by linear_combination -h)
    linear_combination (1 - (x ^ 2 - x + 1)) * h6 -
      (x ^ 2 - x + 1) ^ 2 * (x - (x ^ 2 - x + 1)) * h4
  · rintro ⟨hy, hz, h⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at h
    have hz0 : z ≠ 0 := by
      rintro rfl
      simp at hz
    have hy1 : 1 - y ≠ 0 := right_ne_zero_of_mul_eq_one hz
    have hx1 : x - 1 ≠ 0 := fun h1 => hy1 (by linear_combination -hy - x * h1)
    have hy0 : y ≠ 0 := fun h0 => by
      have : x ^ 4 * (x - 1) = 0 := by linear_combination h + (x ^ 2 - x + 1) * (h0 - hy)
      exact (mul_ne_zero (pow_ne_zero 4 hx0) hx1) this
    obtain ⟨e1, e2, e3, e4⟩ := key hx0 hy0 hz0
    have hxy : x - y ≠ 0 := fun h1 => pow_ne_zero 2 hx1 (by linear_combination -h1 - hy)
    have hyz : y * z - 1 ≠ 0 := fun h1 => hx0 (by
      linear_combination (2 * x ^ 3 - 2 * x ^ 2 + x - 4) * ((1 - y) * (hz + h1) - hz - 2 * hy) -
        4 * h)
    have hz1 : 1 - z ≠ 0 := fun h1 => mul_ne_zero hy0 hz0 (by linear_combination -h1 - hz)
    have hy1' : y - 1 ≠ 0 := fun h => hy1 (by linear_combination -h)
    refine ⟨⟨hx0, hy0, hz0⟩, ?_, ?_, ?_⟩
    · rw [e1, e2]
      field_simp
      linear_combination hy
    · have hB : y ^ 2 * z * (x - y) - x * (1 - y) ^ 2 = 0 := by
        refine (mul_eq_zero.1 (show (1 - y) * _ = 0 from ?_)).resolve_left hy1
        subst hy
        linear_combination (x - 1) ^ 2 * h + (x ^ 2 - x + 1) ^ 2 * (x - (x ^ 2 - x + 1)) * hz
      rw [e2, e3, e4]
      field_simp
      linear_combination -(y * z - 1) * hB
    · rw [e4]
      field_simp
      linear_combination (y * z - 1) * hz

end Published3.RootSum
