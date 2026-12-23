/-
Tests for the rational expansions.
-/
import Canon.Published.MelvinMorton.RationalExpansion
import Canon.MelvinMorton.IntegralExpansion.Sanity
import Mathlib

/-!
# Tests for the rational expansions

* Multiplied by the power `2 n + 1` of the denominator, the coefficient of `(q - 1) ^ n` is the `n`-th
  numerator, and this determines the series.
* The integral Melvin–Morton expansion of the unknot is the rational expansion with denominator `1`
  and numerators `1, 0, 0, …`.
* The expansion of the coloured Jones polynomials of the trefoil begins as the rational expansion with
  denominator `1 + α²`, its Alexander polynomial, and numerators `1, - 2 α² - α⁴, …`.
* With denominator `-1` and all numerators `1` every coefficient is `-1`; with a denominator that has
  no inverse the series is zero.
-/

namespace Published.MelvinMorton

namespace RationalExpansionSanity

open PowerSeries _root_.MelvinMorton

variable {Δ : Polynomial ℤ} {P : ℕ → Polynomial ℤ}

/-- A polynomial with constant coefficient `1` has an inverse among the power series. -/
theorem isUnit_coe (hΔ : Δ.coeff 0 = 1) : IsUnit (Δ : PowerSeries ℤ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
    hΔ]
  exact isUnit_one

/-- Property. The coefficient of `(q - 1) ^ n` is `Pₙ / Δ ^ (2 n + 1)`. -/
theorem coeff_mul_pow (hΔ : Δ.coeff 0 = 1) (n : ℕ) :
    coeff n (rationalExpansion Δ P) * (Δ : PowerSeries ℤ) ^ (2 * n + 1) = P n := by
  rw [rationalExpansion, coeff_mk, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ (isUnit_coe hΔ),
    one_pow, mul_one]

/-- Property. The rational expansion is the only series whose coefficient of `(q - 1) ^ n`, times
`Δ ^ (2 n + 1)`, is `Pₙ` for every `n`. -/
theorem eq_rationalExpansion_iff (hΔ : Δ.coeff 0 = 1) (F : PowerSeries (PowerSeries ℤ)) :
    F = rationalExpansion Δ P ↔
      ∀ n, coeff n F * (Δ : PowerSeries ℤ) ^ (2 * n + 1) = P n := by
  refine ⟨fun h n => h ▸ coeff_mul_pow hΔ n, fun h => ?_⟩
  ext1 n
  exact ((isUnit_coe hΔ).pow (2 * n + 1)).mul_right_cancel ((h n).trans (coeff_mul_pow hΔ n).symm)

/-- Example. The integral Melvin–Morton expansion of the unknot, the closure of the braid on one
strand, is the rational expansion with denominator `1` and numerators `1, 0, 0, …`. -/
theorem isIntegralExpansion_unknot :
    IsIntegralExpansion 1 [] (rationalExpansion 1 (Pi.single 0 1)) := by
  convert MelvinMortonSanity.isIntegralExpansion_unknot using 1
  refine ((eq_rationalExpansion_iff (by simp) 1).2 fun n => ?_).symm
  rcases n with _ | n
  · simp
  · simp [coeff_one]

/-- The first coefficient of a product of two series. -/
theorem coeff_zero_mul {R : Type*} [CommRing R] (F G : PowerSeries R) :
    coeff 0 (F * G) = coeff 0 F * coeff 0 G := by
  simp

/-- The second coefficient of a product of two series. -/
theorem coeff_one_mul' {R : Type*} [CommRing R] (F G : PowerSeries R) :
    coeff 1 (F * G) = coeff 0 F * coeff 1 G + coeff 1 F * coeff 0 G := by
  simp [coeff_one_mul, mul_comm, add_comm]

/-- The products in Habiro's form of the expansion: up to terms in `(q - 1) ^ 2` the product of `n`
factors is `(α²) ^ n`. -/
theorem coeff_prod (n : ℕ) :
    coeff 0 (∏ j ∈ Finset.range n,
        (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1)))) = X ^ n ∧
      coeff 1 (∏ j ∈ Finset.range n,
        (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1)))) = 0 := by
  induction n with
  | zero => simp [coeff_one]
  | succ n ih =>
    have h0 : coeff 0 (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (n + 1))) =
        X := by
      rw [map_sub, coeff_zero_C, coeff_map, MelvinMortonSanity.coeff_zero_alphaSq_eq, map_zero, sub_zero]
    have h1 : coeff 1 (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (n + 1))) =
        0 := by
      rw [map_sub, coeff_map, MelvinMortonSanity.coeff_one_alphaSq_eq, map_zero, sub_zero, coeff_C,
        if_neg one_ne_zero]
    rw [Finset.prod_range_succ]
    constructor
    · rw [coeff_zero_mul, ih.1, h0, pow_succ]
    · rw [coeff_one_mul', ih.1, ih.2, h0, h1, mul_zero, zero_mul, add_zero]

/-- Up to terms in `(q - 1) ^ 2` the expansion of a family in Habiro's form is the sum of the
products `aₙ(q) (α²) ^ n`. -/
theorem coeff_of_partial_sums (a : ℕ → LaurentPolynomial ℤ) (F : PowerSeries (PowerSeries ℤ))
    (hF : ∀ M m i, m + 2 * i < 2 * M → coeff i (coeff m F) =
      coeff i (coeff m (∑ n ∈ Finset.range M,
        PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne (a n)) * ∏ j ∈ Finset.range n,
          (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1))))))
    (m : ℕ) (hm : m ≤ 1) :
    coeff m F = PowerSeries.mk fun i => coeff m (expandAtOne (a i)) := by
  ext i
  rw [hF (i + 2) m i (by omega), coeff_mk, map_sum, map_sum]
  have h (n : ℕ) : coeff i (coeff m (PowerSeries.map (PowerSeries.C (R := ℤ)) (expandAtOne (a n)) *
      ∏ j ∈ Finset.range n,
        (PowerSeries.C X - PowerSeries.map (PowerSeries.C (R := ℤ)) (alphaSq (j + 1))))) =
      if i = n then coeff m (expandAtOne (a n)) else 0 := by
    obtain ⟨h0, h1⟩ := coeff_prod n
    interval_cases m
    · rw [coeff_zero_mul, h0, coeff_map, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
    · rw [coeff_one_mul', h0, h1, mul_zero, zero_add, coeff_map, coeff_C_mul, coeff_X_pow, mul_ite,
        mul_one, mul_zero]
  simp_rw [h]
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (by omega))]

/-- Example. The coloured Jones polynomials of the trefoil in Habiro's form have an expansion that
begins, up to terms in `(q - 1) ^ 2`, as the rational expansion with the Alexander polynomial
`1 + α²` of the trefoil as denominator and the numerators `1` and `- 2 α² - α⁴`. -/
theorem exists_isFamilyExpansion_trefoil (h0 : P 0 = 1)
    (h1 : P 1 = -(Polynomial.C 2 * Polynomial.X) - Polynomial.X ^ 2) :
    ∃ F : PowerSeries (PowerSeries ℤ),
      IsFamilyExpansion (fun N => ∑ n ∈ Finset.range N,
        (-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ) * ∏ j ∈ Finset.range n,
          (LaurentPolynomial.T (N : ℤ) + LaurentPolynomial.T (-(N : ℤ)) -
            LaurentPolynomial.T ((j + 1 : ℕ) : ℤ) - LaurentPolynomial.T (-((j + 1 : ℕ) : ℤ)))) F ∧
      coeff 0 F = coeff 0 (rationalExpansion (1 + Polynomial.X) P) ∧
      coeff 1 F = coeff 1 (rationalExpansion (1 + Polynomial.X) P) := by
  obtain ⟨F, hF, hJ⟩ := MelvinMortonSanity.exists_isFamilyExpansion_of_partial_sums
    fun n => (-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ)
  have hΔ : (1 + Polynomial.X : Polynomial ℤ).coeff 0 = 1 := by simp
  have hc : ((1 + Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) = 1 + X := by simp
  have ha (n : ℕ) : expandAtOne ((-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ)) =
      PowerSeries.C ((-1) ^ n) * (1 + X) ^ (n * (n + 3) / 2) := by
    rw [map_mul, map_pow, map_neg, map_one, map_pow, map_neg, map_one, expandAtOne,
      LaurentPolynomial.eval₂_T, zpow_natCast, Units.val_pow_eq_pow_val, onePlusX]
  refine ⟨F, hJ, ?_, ?_⟩
  · refine ((isUnit_coe hΔ).pow (2 * 0 + 1)).mul_right_cancel (Eq.trans ?_ (coeff_mul_pow hΔ 0).symm)
    rw [coeff_of_partial_sums _ F hF 0 zero_le_one, h0, hc]
    ext i
    simp only [ha]
    rcases i with _ | i
    · simp
    · simp [mul_add, coeff_succ_mul_X, pow_succ, coeff_one]
  · refine ((isUnit_coe hΔ).pow (2 * 1 + 1)).mul_right_cancel (Eq.trans ?_ (coeff_mul_pow hΔ 1).symm)
    rw [coeff_of_partial_sums _ F hF 1 le_rfl, h1, hc]
    have he (n : ℕ) : (2 : ℤ) * ((n * (n + 3) / 2 : ℕ) : ℤ) = n * (n + 3) := by
      have : 2 ∣ n * (n + 3) := by
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact Dvd.dvd.mul_right ⟨k, rfl⟩ _
        · exact Dvd.dvd.mul_left ⟨k + 2, by ring⟩ _
      exact_mod_cast Nat.mul_div_cancel' this
    have hc1 (n : ℕ) : coeff 1 (expandAtOne
        ((-1) ^ n * LaurentPolynomial.T ((n * (n + 3) / 2 : ℕ) : ℤ))) =
        (-1) ^ n * ((n * (n + 3) / 2 : ℕ) : ℤ) := by
      rw [ha, coeff_C_mul, ← hc, ← Polynomial.coe_pow, Polynomial.coeff_coe,
        Polynomial.coeff_one_add_X_pow, Nat.choose_one_right]
    simp only [hc1]
    have h3 (G : PowerSeries ℤ) : G * (1 + X) ^ (2 * 1 + 1) =
        G + PowerSeries.C 3 * (G * X) + PowerSeries.C 3 * (G * X * X) + G * X * X * X := by
      rw [map_ofNat]
      ring
    have hP (i : ℕ) : coeff i ((-(Polynomial.C 2 * Polynomial.X) - Polynomial.X ^ 2 :
        Polynomial ℤ) : PowerSeries ℤ) = if i = 1 then -2 else if i = 2 then -1 else 0 := by
      rw [Polynomial.coeff_coe, Polynomial.coeff_sub, Polynomial.coeff_neg, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow]
      split_ifs <;> omega
    ext i
    rw [h3, hP]
    rcases i with _ | _ | _ | i
    · simp
    · simp only [map_add, coeff_C_mul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_mk]
      norm_num
    · simp only [map_add, coeff_C_mul, coeff_succ_mul_X, coeff_zero_mul_X, coeff_mk]
      norm_num
    · have e0 := he i
      have e1 := he (i + 1)
      have e2 := he (i + 2)
      have e3 := he (i + 3)
      simp only [map_add, coeff_C_mul, coeff_succ_mul_X, coeff_mk, pow_succ]
      rw [if_neg (by omega), if_neg (by omega)]
      generalize ((i * (i + 3) / 2 : ℕ) : ℤ) = a0 at *
      generalize (((i + 1) * (i + 1 + 3) / 2 : ℕ) : ℤ) = a1 at *
      generalize (((i + 2) * (i + 2 + 3) / 2 : ℕ) : ℤ) = a2 at *
      generalize (((i + 3) * (i + 3 + 3) / 2 : ℕ) : ℤ) = a3 at *
      push_cast at e0 e1 e2 e3
      have : a3 - 3 * a2 + 3 * a1 - a0 = 0 := by linarith
      linear_combination (-(-1) ^ i) * this

/-- Value. With denominator `-1` and all numerators `1` every coefficient is `-1`, the power
`2 n + 1` being odd. -/
theorem coeff_rationalExpansion_neg_one (n : ℕ) :
    coeff 0 (coeff n (rationalExpansion (-1) fun _ => 1)) = -1 := by
  have h : Ring.inverse ((-1 : Polynomial ℤ) : PowerSeries ℤ) = -1 := by
    rw [Polynomial.coe_neg, Polynomial.coe_one]
    simpa using Ring.inverse_unit (-1 : (PowerSeries ℤ)ˣ)
  rw [rationalExpansion, coeff_mk, h, Odd.neg_one_pow ⟨n, rfl⟩]
  simp

/-- Default. With a denominator that has no inverse the series is zero. -/
theorem rationalExpansion_two : rationalExpansion 2 P = 0 := by
  have h : Ring.inverse ((2 : Polynomial ℤ) : PowerSeries ℤ) = 0 := by
    refine Ring.inverse_non_unit _ fun h => ?_
    have := PowerSeries.isUnit_iff_constantCoeff.1 h
    rw [← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] at this
    norm_num [Int.isUnit_iff] at this
  ext1 n
  rw [rationalExpansion, coeff_mk, h, zero_pow (by omega), mul_zero, map_zero]

end RationalExpansionSanity

end Published.MelvinMorton
