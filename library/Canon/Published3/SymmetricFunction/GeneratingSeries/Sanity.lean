/-
Tests for the generating series of symmetric functions.
-/
import Canon.Published3.SymmetricFunction.GeneratingSeries
import Canon.Lemmas.SymmetricFunction.CompleteFunctions
import Canon.Lemmas.SymmetricFunction.PowerSumPlethysm
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Tests for the generating series of symmetric functions

* In finitely many variables, with Mathlib's complete and power sum polynomials as coefficients,
  `H(t)` is inverse to the product of the `1 - x_i t`, and `P(t)` is the sum of the
  `x_i / (1 - x_i t)`.
* `P(t)` is the logarithmic derivative of `H(t)`.
* Newton's relation `log H(t) = ∑ p_n t ^ n / n`.
* The first coefficients.
-/

namespace Published3.GeneratingSeriesSanity

open PowerSeries Finset

/-- The coefficients of the two series. -/
theorem coeff_series (R : Type*) [CommRing R] (n : ℕ) :
    coeff n (completeSymmetricSeries R) = SymmetricFunction.complete R n ∧
      coeff n (powerSumSymmetricSeries R) = SymmetricFunction.powerSum R (n + 1) := by
  simp only [completeSymmetricSeries, powerSumSymmetricSeries, coeff_mk, and_self]

/-- The constant term of `H(t)` is `h₀ = 1`. -/
theorem constantCoeff_completeSymmetricSeries (R : Type*) [CommRing R] :
    constantCoeff (completeSymmetricSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, (coeff_series R 0).1]
  exact SymmetricFunction.complete_zero R

/-- The series `H(t) = 1 + h₁ t + h₂ t² + ⋯`, with the variable of index `m` for `h_(m + 1)`. -/
theorem completeSymmetricSeries_values :
    coeff 0 (completeSymmetricSeries ℤ) = 1 ∧ coeff 1 (completeSymmetricSeries ℤ) = .X 0 ∧
      coeff 2 (completeSymmetricSeries ℤ) = .X 1 := by
  simp only [coeff_series]
  exact ⟨SymmetricFunction.complete_zero ℤ, SymmetricFunction.complete_succ ℤ 0,
    SymmetricFunction.complete_succ ℤ 1⟩

/-- The series `P(t) = h₁ + (2 h₂ - h₁²) t + ⋯`. -/
theorem powerSumSymmetricSeries_values :
    coeff 0 (powerSumSymmetricSeries ℤ) = .X 0 ∧
      coeff 1 (powerSumSymmetricSeries ℤ) = 2 * .X 1 - .X 0 * .X 0 := by
  have h1 : SymmetricFunction.powerSum ℤ 1 = .X 0 := by
    have := SymmetricFunction.succ_mul_complete ℤ 0
    simpa [SymmetricFunction.complete] using this.symm
  refine ⟨by rw [(coeff_series ℤ 0).2, h1], ?_⟩
  have := SymmetricFunction.succ_mul_complete ℤ 1
  rw [sum_range_succ, sum_range_one, h1, SymmetricFunction.complete_succ] at this
  simp [SymmetricFunction.complete] at this
  rw [(coeff_series ℤ 1).2]
  linear_combination -this

/-- **The logarithmic derivative.**  `H'(t) = P(t) H(t)`. -/
theorem derivative_completeSymmetricSeries (R : Type*) [CommRing R] :
    d⁄dX _ (completeSymmetricSeries R) =
      powerSumSymmetricSeries R * completeSymmetricSeries R := by
  ext1 n
  rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    fun i j => coeff i (powerSumSymmetricSeries R) * coeff j (completeSymmetricSeries R), mul_comm]
  simp only [coeff_series]
  exact_mod_cast SymmetricFunction.succ_mul_complete R n

/-- **Newton's relation.**  Over the rational numbers, `log H(t) = ∑ p_n t ^ n / n`. -/
theorem logOf_completeSymmetricSeries :
    logOf (completeSymmetricSeries ℚ) =
      PowerSeries.mk fun n => (n : ℚ)⁻¹ • SymmetricFunction.powerSum ℚ n := by
  set H := completeSymmetricSeries ℚ with hH
  have h0 : constantCoeff H = 1 := constantCoeff_completeSymmetricSeries ℚ
  have hs : HasSubst (H - 1) := HasSubst.of_constantCoeff_zero' (by simp [h0])
  -- the series `1 - X + X² - ⋯` at `H - 1` is the inverse of `H`
  have hinv : ((d⁄dX _ (log (MvPolynomial ℕ ℚ))).subst (H - 1)) * H = 1 := by
    have h : d⁄dX _ (log (MvPolynomial ℕ ℚ)) * (1 + X) = 1 := by
      rw [deriv_log]
      ext1 n
      cases n with
      | zero => simp
      | succ n => simp [mul_add, coeff_succ_mul_X, pow_succ, coeff_one]
    have := congrArg (PowerSeries.subst (H - 1)) h
    rwa [subst_mul hs, subst_add hs, subst_X hs, ← coe_substAlgHom hs, map_one, add_sub_cancel,
      coe_substAlgHom hs] at this
  refine derivative.ext ?_ ?_
  · rw [logOf_eq, derivative_subst hs, map_sub, derivative_one, sub_zero, hH,
      derivative_completeSymmetricSeries, ← hH, mul_comm (powerSumSymmetricSeries ℚ), ← mul_assoc,
      hinv, one_mul]
    ext1 n
    rw [coeff_derivative, coeff_mk, (coeff_series ℚ n).2, Algebra.smul_def, mul_comm, ← mul_assoc,
      show ((n : MvPolynomial ℕ ℚ) + 1) = algebraMap ℚ _ ((n : ℚ) + 1) by simp, ← map_mul]
    rw [Nat.cast_succ, mul_inv_cancel₀ (Nat.cast_add_one_ne_zero n), map_one, one_mul]
  · rw [constantCoeff_logOf h0, ← coeff_zero_eq_constantCoeff_apply]
    simp

section Variables

variable (R : Type*) [CommRing R] (N : ℕ)

/-- The symmetric functions in `N` variables: `h_n` becomes the complete homogeneous polynomial. -/
noncomputable def inVariables : MvPolynomial ℕ R →ₐ[R] MvPolynomial (Fin N) R :=
  MvPolynomial.aeval fun m => MvPolynomial.hsymm (Fin N) R (m + 1)

/-- The image of `h_n` is the complete homogeneous polynomial of degree `n`. -/
theorem inVariables_complete (n : ℕ) :
    inVariables R N (SymmetricFunction.complete R n) = MvPolynomial.hsymm (Fin N) R n := by
  cases n with
  | zero => rw [SymmetricFunction.complete_zero, map_one, MvPolynomial.hsymm_zero]
  | succ m => rw [SymmetricFunction.complete_succ, inVariables, MvPolynomial.aeval_X]

/-- The complete homogeneous polynomials are the coefficients of the product of the geometric
series. -/
theorem coeff_prod_geometric (n : ℕ) :
    coeff n (∏ i : Fin N, PowerSeries.mk fun d => (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ d) =
      MvPolynomial.hsymm (Fin N) R n := by
  rw [coeff_prod, MvPolynomial.hsymm]
  refine (Finset.sum_bij (fun (s : Sym (Fin N) n) _ => Multiset.toFinsupp s.1) ?_ ?_ ?_ ?_).symm
  · intro s _
    rw [mem_finsuppAntidiag]
    exact ⟨(Multiset.sum_count_eq_card fun _ _ => mem_univ _).trans s.2, fun _ _ => mem_univ _⟩
  · intro s _ s' _ h
    exact Sym.coe_injective (Multiset.toFinsupp.injective h)
  · intro l hl
    refine ⟨⟨Finsupp.toMultiset l, ?_⟩, mem_univ _, by simp⟩
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ fun _ => rfl]
    exact (mem_finsuppAntidiag.1 hl).1
  · intro s _
    rw [Finset.prod_multiset_map_count]
    simp only [coeff_mk, Multiset.toFinsupp_apply]
    exact prod_subset (subset_univ _) fun i _ hi => by
      rw [Multiset.count_eq_zero_of_notMem (by simpa using hi), pow_zero]

/-- **The product formula.**  In `N` variables `H(t)` is the inverse of `∏ (1 - x_i t)`. -/
theorem map_completeSymmetricSeries_mul_prod :
    PowerSeries.map (inVariables R N).toRingHom (completeSymmetricSeries R) *
      ∏ i : Fin N, (1 - PowerSeries.C (MvPolynomial.X i : MvPolynomial (Fin N) R) * X) = 1 := by
  have h : PowerSeries.map (inVariables R N).toRingHom (completeSymmetricSeries R) =
      ∏ i : Fin N, PowerSeries.mk fun d => (MvPolynomial.X i : MvPolynomial (Fin N) R) ^ d := by
    ext1 n
    rw [coeff_prod_geometric, coeff_map, (coeff_series R n).1]
    exact inVariables_complete R N n
  rw [h, ← prod_mul_distrib]
  refine prod_eq_one fun i _ => ?_
  ext1 d
  rw [mul_sub, mul_one, mul_left_comm, map_sub, coeff_C_mul]
  cases d with
  | zero => simp
  | succ d => simp [coeff_succ_mul_X, pow_succ']

/-- In `N` variables the power sums are the sums of the powers. -/
theorem inVariables_powerSum (n : ℕ) :
    inVariables R N (SymmetricFunction.powerSum R (n + 1)) =
      MvPolynomial.psum (Fin N) R (n + 1) := by
  refine JacobiTrudi.eq_sum_pow_of_newton
    (p := fun j => inVariables R N (SymmetricFunction.powerSum R j)) MvPolynomial.X (fun j => ?_) n
  have hc : ∀ m, JacobiTrudi.completeHom (MvPolynomial.X : Fin N → MvPolynomial (Fin N) R) m =
      MvPolynomial.hsymm (Fin N) R m := coeff_prod_geometric R N
  have h := congrArg (inVariables R N) (SymmetricFunction.succ_mul_complete R j)
  rw [map_mul, map_natCast, map_sum, inVariables_complete] at h
  rw [hc, h]
  exact sum_congr rfl fun i _ => by rw [map_mul, inVariables_complete, hc]

/-- **The sum formula.**  In `N` variables `P(t)` is the sum of the `x_i / (1 - x_i t)`: each
summand times `1 - x_i t` is `x_i`. -/
theorem map_powerSumSymmetricSeries :
    ∃ f : Fin N → PowerSeries (MvPolynomial (Fin N) R),
      (∀ i, f i * (1 - PowerSeries.C (MvPolynomial.X i) * X) = PowerSeries.C (MvPolynomial.X i)) ∧
        PowerSeries.map (inVariables R N).toRingHom (powerSumSymmetricSeries R) = ∑ i, f i := by
  refine ⟨fun i => PowerSeries.mk fun d => MvPolynomial.X i ^ (d + 1), fun i => ?_, ?_⟩
  · ext1 d
    rw [mul_sub, mul_one, mul_left_comm, map_sub, coeff_C_mul, coeff_C]
    cases d with
    | zero => simp
    | succ d => simp [coeff_succ_mul_X, pow_succ']
  · ext1 n
    rw [coeff_map, (coeff_series R n).2, map_sum]
    simp only [coeff_mk]
    exact inVariables_powerSum R N n

end Variables

end Published3.GeneratingSeriesSanity
