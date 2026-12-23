import Canon.Other.Proofs.Lemmas.KnotPolynomial.HExpansion
import Mathlib.Algebra.Polynomial.Div

/-!
# The order at `q = 1` of a Laurent polynomial

A Laurent polynomial that vanishes to order `k` at `exp (a h)` is a multiple of `(q - 1) ^ k`.

## Main results

* `Canon.X_sub_one_pow_dvd_of_X_pow_dvd_expSubst`
-/

noncomputable section

open Finset LaurentPolynomial Canon.KnotPolynomial

namespace Canon

/-- Vanishing to order `k` at `T = exp (a h)` is divisibility by `(T - 1) ^ k`. -/
theorem X_sub_one_pow_dvd_of_X_pow_dvd_expSubst {a : ℚ} (ha : a ≠ 0) {k : ℕ} {y : ℤ[T;T⁻¹]}
    (h : PowerSeries.X ^ k ∣ expSubst a y) : ((T 1 : ℤ[T;T⁻¹]) - 1) ^ k ∣ y := by
  rcases eq_or_ne y 0 with rfl | hy
  · exact dvd_zero _
  obtain ⟨N, P, hP⟩ := LaurentPolynomial.exists_T_pow y
  have hP0 : P ≠ 0 := fun h0 => hy ((mul_eq_zero.1 (by rw [← hP, h0, map_zero])).resolve_right
    (isUnit_T (R := ℤ) (N : ℤ)).ne_zero)
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP0 1
  set m := P.rootMultiplicity 1
  suffices hk : k ≤ m by
    have hdvd : ((T 1 : ℤ[T;T⁻¹]) - 1) ^ k ∣ y * T N := by
      rw [← hP, hPQ, map_mul, map_pow, map_sub, Polynomial.toLaurent_X, map_one, map_one]
      exact (pow_dvd_pow _ hk).mul_right _
    exact (isUnit_T (R := ℤ) (N : ℤ)).dvd_mul_right.1 hdvd
  have hconst : ∀ R : Polynomial ℤ,
      PowerSeries.constantCoeff (expSubst a (Polynomial.toLaurent R)) = (R.eval 1 : ℤ) := by
    intro R
    induction R using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, hf, hg, Polynomial.eval_add, Int.cast_add]
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.toLaurent_C,
        Polynomial.toLaurent_X, map_mul, map_pow, map_mul, map_pow, expSubst_T]
      simp
  obtain ⟨u, hu⟩ : PowerSeries.X ∣ (expUnit a : PowerSeries ℚ) - 1 :=
    PowerSeries.X_dvd_iff.2 (by simp)
  have hu0 : PowerSeries.constantCoeff u = a := by
    have := congrArg (PowerSeries.coeff 1) hu
    rw [PowerSeries.coeff_succ_X_mul, map_sub, coeff_expUnit,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    simpa using this.symm
  set r := u ^ m * expSubst a (Polynomial.toLaurent Q)
  have hr : PowerSeries.constantCoeff r ≠ 0 := by
    rw [map_mul, map_pow, hu0, hconst]
    refine mul_ne_zero (pow_ne_zero _ ha) (Int.cast_ne_zero.2 fun h0 => hQ ?_)
    rw [map_one, ← Polynomial.C_1, Polynomial.dvd_iff_isRoot]
    exact h0
  have he : expSubst a (y * T N) = PowerSeries.X ^ m * r := by
    rw [← hP, hPQ, map_mul, map_pow, map_sub, Polynomial.toLaurent_X, map_one, map_one, map_mul,
      map_pow, map_sub, map_one, expSubst_T, Int.cast_one, mul_one, hu, mul_pow, mul_assoc]
  by_contra hlt
  have hd : PowerSeries.X ^ k ∣ expSubst a (y * T N) := by
    rw [map_mul]
    exact h.mul_right _
  have := PowerSeries.X_pow_dvd_iff.1 hd m (not_le.1 hlt)
  rw [he, ← PowerSeries.coeff_zero_eq_constantCoeff_apply] at *
  exact hr (by simpa [PowerSeries.coeff_X_pow_mul'] using this)

end Canon

end
