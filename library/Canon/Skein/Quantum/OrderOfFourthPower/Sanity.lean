/-
Tests for `Skein.orderOfFourthPower`.
-/
import Canon.Skein.Quantum.OrderOfFourthPower
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Tests for `m = ord(ζ⁴)`

* for a complex root of unity, `m` is positive and is the least positive exponent that kills
  `ζ⁴`; and `ζ⁴` is a primitive `m`-th root of unity;
* the formula `m = ord(ζ) / gcd(4, ord(ζ))`, and its three cases by the residue of `ord(ζ)`
  modulo `4`;
* values: `m = 1` at `1`, `-1` and `i`; `m = n / gcd(4, n)` at a primitive `n`-th root of unity,
  so `3`, `3`, `2`, `3` at `exp(2πi/n)` for `n = 3`, `6`, `8`, `12`;
* off the roots of unity (at `ζ = 2`) the value is `0`.
-/

namespace OrderOfFourthPowerSanity

open Skein

/-- For a complex root of unity `ζ`, `m` is positive. -/
theorem orderOfFourthPower_pos {ζ : ℂ} {n : ℕ} (hn : 0 < n) (hζ : ζ ^ n = 1) :
    0 < orderOfFourthPower ζ := by
  refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩)
  rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]

/-- `(ζ⁴) ^ m = 1`. -/
theorem pow_four_pow_orderOfFourthPower (ζ : ℂ) : (ζ ^ 4) ^ orderOfFourthPower ζ = 1 :=
  pow_orderOf_eq_one _

/-- `m` is the least positive exponent that kills `ζ⁴`. -/
theorem orderOfFourthPower_le {ζ : ℂ} {k : ℕ} (hk : 0 < k) (h : (ζ ^ 4) ^ k = 1) :
    orderOfFourthPower ζ ≤ k :=
  orderOf_le_of_pow_eq_one hk h

/-- The fourth power `ζ⁴` is a primitive `m`-th root of unity. -/
theorem isPrimitiveRoot_pow_four (ζ : ℂ) : IsPrimitiveRoot (ζ ^ 4) (orderOfFourthPower ζ) :=
  IsPrimitiveRoot.orderOf _

/-- The source's formula `m = ord(ζ) / gcd(4, ord(ζ))`. -/
theorem orderOfFourthPower_eq_div_gcd (ζ : ℂ) :
    orderOfFourthPower ζ = orderOf ζ / Nat.gcd 4 (orderOf ζ) := by
  unfold orderOfFourthPower
  rw [orderOf_pow' ζ (by norm_num : (4 : ℕ) ≠ 0), Nat.gcd_comm]

/-- If `ord(ζ)` is odd then `m = ord(ζ)`. -/
theorem orderOfFourthPower_of_odd {ζ : ℂ} (h : orderOf ζ % 2 = 1) :
    orderOfFourthPower ζ = orderOf ζ := by
  have h2 : Nat.Coprime 2 (orderOf ζ) :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by omega)
  have hc : Nat.Coprime 4 (orderOf ζ) := Nat.Coprime.pow_left 2 h2
  rw [orderOfFourthPower_eq_div_gcd, hc, Nat.div_one]

/-- If `ord(ζ) ≡ 2` modulo `4` then `m = ord(ζ) / 2`. -/
theorem orderOfFourthPower_of_mod_four_eq_two {ζ : ℂ} (h : orderOf ζ % 4 = 2) :
    orderOfFourthPower ζ = orderOf ζ / 2 := by
  have hg : Nat.gcd 4 (orderOf ζ) = 2 := by
    rw [Nat.gcd_rec, h]
    rfl
  rw [orderOfFourthPower_eq_div_gcd, hg]

/-- If `4` divides `ord(ζ)` then `m = ord(ζ) / 4`. -/
theorem orderOfFourthPower_of_four_dvd {ζ : ℂ} (h : 4 ∣ orderOf ζ) :
    orderOfFourthPower ζ = orderOf ζ / 4 := by
  rw [orderOfFourthPower_eq_div_gcd, Nat.gcd_eq_left h]

/-- At a primitive `n`-th root of unity, `m = n / gcd(4, n)`. -/
theorem orderOfFourthPower_of_isPrimitiveRoot {ζ : ℂ} {n : ℕ} (h : IsPrimitiveRoot ζ n) :
    orderOfFourthPower ζ = n / Nat.gcd 4 n := by
  rw [orderOfFourthPower_eq_div_gcd, ← h.eq_orderOf]

/-- `m = 1` at `ζ = 1`. -/
theorem orderOfFourthPower_one : orderOfFourthPower (1 : ℂ) = 1 := by
  unfold orderOfFourthPower
  rw [one_pow, orderOf_one]

/-- `m = 1` at `ζ = -1`, whose order is `2`. -/
theorem orderOfFourthPower_neg_one : orderOfFourthPower (-1 : ℂ) = 1 := by
  unfold orderOfFourthPower
  rw [show ((-1 : ℂ)) ^ 4 = 1 by norm_num, orderOf_one]

/-- `m = 1` at `ζ = i`, whose order is `4`. -/
theorem orderOfFourthPower_I : orderOfFourthPower Complex.I = 1 := by
  unfold orderOfFourthPower
  rw [Complex.I_pow_four, orderOf_one]

/-- The values at the primitive roots of unity `exp(2πi/n)` for `n = 3, 6, 8, 12`. -/
theorem orderOfFourthPower_exp :
    orderOfFourthPower (Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))) = 3 ∧
      orderOfFourthPower (Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ))) = 3 ∧
      orderOfFourthPower (Complex.exp (2 * Real.pi * Complex.I / (8 : ℕ))) = 2 ∧
      orderOfFourthPower (Complex.exp (2 * Real.pi * Complex.I / (12 : ℕ))) = 3 :=
  ⟨orderOfFourthPower_of_isPrimitiveRoot (Complex.isPrimitiveRoot_exp 3 (by norm_num)),
    orderOfFourthPower_of_isPrimitiveRoot (Complex.isPrimitiveRoot_exp 6 (by norm_num)),
    orderOfFourthPower_of_isPrimitiveRoot (Complex.isPrimitiveRoot_exp 8 (by norm_num)),
    orderOfFourthPower_of_isPrimitiveRoot (Complex.isPrimitiveRoot_exp 12 (by norm_num))⟩

/-- Off the roots of unity the value is `0`: so it is at `ζ = 2`. -/
theorem orderOfFourthPower_two : orderOfFourthPower (2 : ℂ) = 0 := by
  unfold orderOfFourthPower
  rw [orderOf_eq_zero_iff']
  intro n hn h
  have h1 : ‖((2 : ℂ) ^ 4) ^ n‖ = 1 := by rw [h, norm_one]
  rw [norm_pow, norm_pow, Complex.norm_ofNat] at h1
  have h2 : (1 : ℝ) < ((2 : ℝ) ^ 4) ^ n := one_lt_pow₀ (by norm_num) hn.ne'
  linarith

end OrderOfFourthPowerSanity
