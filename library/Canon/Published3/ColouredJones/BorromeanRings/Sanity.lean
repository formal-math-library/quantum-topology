/-
Tests for Habiro's formula for the Borromean rings.
-/
import Canon.Published3.ColouredJones.BorromeanRings
import Canon.Published3.QuantumGroup.SineFactorial.Sanity

/-!
# Tests for the coloured Jones polynomials of the Borromean rings

* The value does not depend on the order of the colours.
* A component of the colour `1` may be removed, and what remains is the unlink of two components:
  the value at `(k, l, 1)` is `[k] [l]`.  A component of the colour `0` gives `0`.
* At the colours `(2, 2, 2)` the value is that of the Jones polynomial of the Borromean rings,
  `-t³ + 3t² - 2t + 4 - 2t⁻¹ + 3t⁻² - t⁻³`, times that of the unknot.
-/

namespace Published3

open Complex

/-- The summands do not change when the first two colours are exchanged. -/
theorem borromeanTerm_swap (r k l n j : ℕ) : borromeanTerm r k l n j = borromeanTerm r l k n j := by
  unfold borromeanTerm
  ring

/-- The summands do not change when the colours are rotated. -/
theorem borromeanTerm_rotate (r k l n j : ℕ) :
    borromeanTerm r k l n j = borromeanTerm r l n k j := by
  unfold borromeanTerm
  ring

/-- The first two components of the Borromean rings can be exchanged. -/
theorem borromeanSum_swap (r k l n : ℕ) : borromeanSum r k l n = borromeanSum r l k n := by
  unfold borromeanSum
  rw [min_left_comm]
  exact Finset.sum_congr rfl fun j _ => borromeanTerm_swap r k l n j

/-- The three components of the Borromean rings can be permuted cyclically. -/
theorem borromeanSum_rotate (r k l n : ℕ) : borromeanSum r k l n = borromeanSum r l n k := by
  unfold borromeanSum
  rw [show min k (min l n) = min l (min n k) by omega]
  exact Finset.sum_congr rfl fun j _ => borromeanTerm_rotate r k l n j

/-- The colour `0` gives the value `0`. -/
theorem borromeanSum_zero (r k l : ℕ) : borromeanSum r k l 0 = 0 := by
  simp [borromeanSum]

/-- Without one component the Borromean rings are an unlink: at the colours `k`, `l` and `1` the
value is `[k] [l]`, with `[k] = sin (2πk/r) / sin (2π/r)`. -/
theorem borromeanSum_one {r k l : ℕ} (hr : Odd r) (h3 : 3 ≤ r) (hk : 1 ≤ k) (hl : 1 ≤ l)
    (hk' : k ≤ r) (hl' : l ≤ r) :
    borromeanSum r k l 1 =
      Real.sin (2 * Real.pi * k / r) / Real.sin (2 * Real.pi / r) *
        (Real.sin (2 * Real.pi * l / r) / Real.sin (2 * Real.pi / r)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' hl
  have h0 : ∀ n < r, sineFactorial r n ≠ 0 := fun n hn => by
    rw [Ne, sineFactorial_eq_zero_iff hr]
    omega
  have h1 : sineFactorial r 1 = 2 * Real.sin (2 * Real.pi / r) := by
    simpa [sineFactorial_zero_right] using sineFactorial_succ r 0
  have hs : Real.sin (2 * Real.pi / r) ≠ 0 := fun h => h0 1 (by omega) (by rw [h1, h, mul_zero])
  have hmin : min (k + 1) (min (l + 1) 1) = 1 := by omega
  have hk0 := h0 k (by omega)
  have hl0 := h0 l (by omega)
  rw [borromeanSum, hmin, Finset.sum_range_one, borromeanTerm]
  simp only [pow_zero, add_zero, Nat.sub_zero, Nat.add_sub_cancel, mul_zero, zero_add,
    Nat.sub_self, sineFactorial_zero_right, sineFactorial_succ r k, sineFactorial_succ r l, h1]
  push_cast
  field_simp

/-- The two summands at the colours `2`, `2` and `2`. -/
theorem borromeanSum_two_two_two {r : ℕ} (h1 : sineFactorial r 1 ≠ 0) :
    borromeanSum r 2 2 2 =
      sineFactorial r 2 ^ 3 / sineFactorial r 1 ^ 6 - sineFactorial r 3 * sineFactorial r 1 := by
  rw [borromeanSum, show min 2 (min 2 2) = 2 from rfl, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [borromeanTerm, sineFactorial_zero_right, pow_zero, pow_one, add_zero, mul_zero,
    zero_add, mul_one, Nat.reduceAdd, Nat.reduceSub]
  field_simp
  ring

/-- At the level `12` the second summand at the colours `2`, `2` and `2` is `-2 √3`. -/
theorem borromeanTerm_twelve : borromeanTerm 12 2 2 2 1 = -(2 * Real.sqrt 3) := by
  have h1 : sineFactorial 12 1 = 1 := by
    rw [sineFactorial_succ, sineFactorial_zero_right,
      show 2 * Real.pi * ((0 : ℕ) + 1) / (12 : ℕ) = Real.pi / 6 by push_cast; ring,
      Real.sin_pi_div_six]
    norm_num
  have h3 : sineFactorial 12 3 = 2 * Real.sqrt 3 := by
    rw [sineFactorial_succ, sineFactorial_succ, h1,
      show 2 * Real.pi * ((1 : ℕ) + 1) / (12 : ℕ) = Real.pi / 3 by push_cast; ring,
      show 2 * Real.pi * ((2 : ℕ) + 1) / (12 : ℕ) = Real.pi / 2 by push_cast; ring,
      Real.sin_pi_div_three, Real.sin_pi_div_two]
    ring
  have hs : Real.sqrt 3 ≠ 0 := by positivity
  simp only [borromeanTerm, sineFactorial_zero_right, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul,
    h1, h3]
  field_simp

/-- At the colours `2`, `2` and `2` the value at `t = e^{4πi/r}` is the product of the value
`s + s⁻¹` of the unknot, where `s = e^{2πi/r}`, and the value of the Jones polynomial
`-t³ + 3t² - 2t + 4 - 2t⁻¹ + 3t⁻² - t⁻³` of the Borromean rings. -/
theorem borromeanSum_eq_jones {r : ℕ} (hr : Odd r) (h5 : 5 ≤ r) {s t : ℂ}
    (hs : s = exp (2 * Real.pi * I / r)) (ht : t = s ^ 2) :
    (borromeanSum r 2 2 2 : ℂ) = (s + s⁻¹) *
      (-t ^ 3 + 3 * t ^ 2 - 2 * t + 4 - 2 * t⁻¹ + 3 * (t ^ 2)⁻¹ - (t ^ 3)⁻¹) := by
  have h0 : ∀ n < r, (sineFactorial r n : ℂ) ≠ 0 := fun n hn => by
    rw [Ne, ofReal_eq_zero, sineFactorial_eq_zero_iff hr]
    omega
  have hs0 : s ≠ 0 := by rw [hs]; exact exp_ne_zero _
  have hc : ∀ n, (sineFactorial r n : ℂ) = (-I) ^ n * QuantumGroup.curlyFactorial r n := by
    intro n
    rw [curlyFactorial_eq_I_pow_mul_sineFactorial, ← mul_assoc, ← mul_pow]
    simp
  have e1 : (sineFactorial r 1 : ℂ) = -I * (s - s⁻¹) := by
    rw [hc, QuantumGroup.curlyFactorial_one_right, hs, pow_one]
  have e2 : (sineFactorial r 2 : ℂ) = -(s - s⁻¹) ^ 2 * (s + s⁻¹) := by
    rw [hc 2, QuantumGroup.curlyFactorial_succ_eq, QuantumGroup.curlyFactorial_one_right, ← hs,
      neg_sq, I_sq]
    field_simp
    ring
  have e3 : (sineFactorial r 3 : ℂ) = I * (s - s⁻¹) ^ 2 * (s + s⁻¹) * (s ^ 3 - (s ^ 3)⁻¹) := by
    rw [hc 3, QuantumGroup.curlyFactorial_succ_eq, ← hs, pow_succ, mul_mul_mul_comm, ← hc 2, e2]
    ring
  have ha : s - s⁻¹ ≠ 0 := by
    intro h
    have h1 : (sineFactorial r 1 : ℂ) = 0 := by rw [e1, h, mul_zero]
    exact h0 1 (by omega) h1
  have h6 : (-I * (s - s⁻¹)) ^ 6 = -(s - s⁻¹) ^ 6 := by
    rw [mul_pow, show (-I) ^ 6 = (I ^ 2) ^ 3 by ring, I_sq]
    ring
  rw [borromeanSum_two_two_two (ofReal_ne_zero.1 (h0 1 (by omega)))]
  push_cast
  rw [e1, e2, e3, h6, ht]
  have hq : (-(s - s⁻¹) ^ 2 * (s + s⁻¹)) ^ 3 / -(s - s⁻¹) ^ 6 = (s + s⁻¹) ^ 3 := by
    rw [div_eq_iff (neg_ne_zero.2 (pow_ne_zero _ ha))]
    ring
  rw [hq]
  have hI : I * (s - s⁻¹) ^ 2 * (s + s⁻¹) * (s ^ 3 - (s ^ 3)⁻¹) * (-I * (s - s⁻¹)) =
      (s - s⁻¹) ^ 3 * (s + s⁻¹) * (s ^ 3 - (s ^ 3)⁻¹) := by
    linear_combination (-(s - s⁻¹) ^ 3 * (s + s⁻¹) * (s ^ 3 - (s ^ 3)⁻¹)) * I_sq
  rw [hI]
  field_simp
  ring

end Published3
