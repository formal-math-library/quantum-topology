/-
Tests for series that are regular in the second variable.
-/
import Canon.Lemmas.SkeinStructure.PlaneGerm.YRegular
import Canon.Published2.PlaneGerm.Regular

/-!
# Tests for series that are regular in the second variable

The cusp `y² - x³` is regular of order two in `y` and, with the variables exchanged, of order three.
A multiple of `x` is regular of no order. Orders add up under products, a series of order zero is a
unit, and a series of order `n` is a unit times a polynomial of degree `n` in `y`.
-/

namespace Published2.PlaneGerm.RegularSanity

open MvPowerSeries PlaneCurve

variable {n : ℕ} {f g : convergentSeries}

/-- The condition on the coefficients of the powers of `y`. -/
theorem isYRegular_iff :
    IsYRegular n f ↔ (∀ k < n, coeff (Finsupp.single (1 : Fin 2) k) f.1 = 0) ∧
      coeff (Finsupp.single (1 : Fin 2) n) f.1 ≠ 0 := by
  rw [IsYRegular, PowerSeries.order_eq_nat, and_comm]
  simp only [PowerSeries.coeff_mk]

/-- The order is unique. -/
theorem isYRegular_unique {m : ℕ} (hm : IsYRegular m f) (hn : IsYRegular n f) : m = n :=
  Nat.cast_injective (hm.symm.trans hn)

/-- Orders add up under products. -/
theorem isYRegular_mul_iff :
    IsYRegular n (f * g) ↔ ∃ i j, i + j = n ∧ IsYRegular i f ∧ IsYRegular j g := by
  simp only [isYRegular_iff]
  exact ⟨SkeinStructure.PlaneGerm.IsYRegular.exists_of_mul, fun ⟨i, j, h, hf, hg⟩ =>
    h ▸ SkeinStructure.PlaneGerm.IsYRegular.mul hf hg⟩

/-- A series that is regular of order `n` is a unit times a monic polynomial of degree `n` in `y`
over `ℂ{x}`, its Weierstrass polynomial. -/
theorem exists_weierstrass (h : IsYRegular n f) :
    ∃ W : Polynomial SkeinStructure.PlaneGerm.xSeries, W.Monic ∧ W.natDegree = n ∧
      Associated f (SkeinStructure.PlaneGerm.toSeries W) := by
  obtain ⟨W, hm, hn, -, ha⟩ := SkeinStructure.PlaneGerm.exists_weierstrass (isYRegular_iff.1 h)
  exact ⟨W, hm, hn, ha⟩

/-- A series is a unit exactly when it is regular of order zero. -/
theorem isYRegular_zero_iff : IsYRegular 0 f ↔ constantCoeff f.1 ≠ 0 := by
  simp [isYRegular_iff]

private theorem coeff_sub_pow (i j : Fin 2) (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    coeff d (PlaneCurve.X i ^ a - PlaneCurve.X j ^ b : convergentSeries).1 =
      (if d = Finsupp.single i a then 1 else 0) - if d = Finsupp.single j b then 1 else 0 := by
  classical
  show coeff d ((MvPowerSeries.X (R := ℂ) i) ^ a - MvPowerSeries.X j ^ b) = _
  rw [map_sub, X_pow_eq, X_pow_eq, coeff_monomial, coeff_monomial]

/-- The series `y² - x ^ k`, for `k ≠ 0`, is regular of order two in `y`. -/
theorem isYRegular_sub_pow {k : ℕ} (hk : k ≠ 0) :
    IsYRegular 2 (PlaneCurve.X 1 ^ 2 - PlaneCurve.X 0 ^ k) := by
  rw [isYRegular_iff]
  refine ⟨fun j hj => ?_, ?_⟩ <;> rw [coeff_sub_pow]
  · simp [Finsupp.single_eq_single_iff, hj.ne, hk]
  · simp [Finsupp.single_eq_single_iff]

/-- The cusp `y² - x³` is regular of order two in `y`. -/
theorem isYRegular_cusp : IsYRegular 2 (PlaneCurve.X 1 ^ 2 - PlaneCurve.X 0 ^ 3) :=
  isYRegular_sub_pow three_ne_zero

/-- With the variables exchanged the cusp is regular of order three in `y`. -/
theorem isYRegular_cusp_swap : IsYRegular 3 (PlaneCurve.X 0 ^ 2 - PlaneCurve.X 1 ^ 3) := by
  rw [isYRegular_iff]
  refine ⟨fun k hk => ?_, ?_⟩ <;> rw [coeff_sub_pow]
  · simp [Finsupp.single_eq_single_iff, hk.ne]
  · simp [Finsupp.single_eq_single_iff]

/-- The series `x` vanishes on the line `x = 0`, so it is regular of no order in `y`. -/
theorem not_isYRegular_X : ¬ IsYRegular n (PlaneCurve.X 0) := fun h => by
  classical
  refine (isYRegular_iff.1 h).2 ?_
  show coeff _ (MvPowerSeries.X (R := ℂ) (0 : Fin 2)) = 0
  rw [coeff_X, if_neg (by simp [Finsupp.single_eq_single_iff])]

end Published2.PlaneGerm.RegularSanity
