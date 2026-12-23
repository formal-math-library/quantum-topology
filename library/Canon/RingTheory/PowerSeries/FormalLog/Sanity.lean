import Canon.RingTheory.PowerSeries.FormalLog
import Canon.Lemmas.PowerSeries.LogOf
import Canon.Lemmas.PowerSeries.LogOfCoeff
import Canon.RingTheory.GradedCompletionExp

/-!
# Tests for the formal logarithm of a power series

The logarithm of `1 + X` is the series `X - X ^ 2 / 2 + X ^ 3 / 3 - ⋯`; the logarithm of the
exponential series is `X`, and of `e ^ (a X)` it is `a X`; the logarithm of a product is the
sum of the logarithms; the logarithm `L` of `f` is the series without constant term with
`f * L' = f'`, and its exponential is `f`. For a series with constant coefficient `1` the
definition agrees with Mathlib's `PowerSeries.logOf`. On constant series, where there is no
logarithm, the value is `0`. For every series the definition agrees with the logarithm
`GradedCompletion.log` of the graded completion, read in the power series ring `ℚ⟦X⟧`.
-/

namespace PowerSeries.FormalLog.Sanity

open PowerSeries

/-- For a series with constant coefficient `1` the formal logarithm is Mathlib's logarithm,
the series `log (1 + X)` with `f - 1` substituted for `X`. -/
theorem formalLog_eq_logOf {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) : formalLog f = logOf f := by
  ext m
  rw [formalLog, coeff_mk, coeff_logOf_eq_sum hf]

/-- The formal logarithm has no constant term. -/
theorem constantCoeff_formalLog (f : ℚ⟦X⟧) : constantCoeff (formalLog f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, formalLog, coeff_mk, Finset.range_zero,
    Finset.sum_empty]

/-- The logarithm of `1` is `0`. -/
theorem formalLog_one : formalLog (1 : ℚ⟦X⟧) = 0 := by
  ext m
  rw [formalLog, coeff_mk, sub_self, map_zero]
  exact Finset.sum_eq_zero fun j _ => by rw [zero_pow (Nat.succ_ne_zero j), map_zero, mul_zero]

/-- The logarithm of `1 + X` is the series `X - X ^ 2 / 2 + X ^ 3 / 3 - ⋯`: the coefficient
of `X ^ m` is `(-1) ^ (m + 1) / m` for `m ≥ 1`. -/
theorem coeff_formalLog_one_add_X (m : ℕ) :
    coeff m (formalLog (1 + X : ℚ⟦X⟧)) = if m = 0 then 0 else (-1) ^ (m + 1) / (m : ℚ) := by
  rw [formalLog_eq_logOf (by simp), logOf_one_add_X, coeff_log]
  simp

/-- The coefficient of `X ^ 3` in the logarithm of `1 + X` is `1 / 3`. -/
theorem coeff_three_formalLog_one_add_X : coeff 3 (formalLog (1 + X : ℚ⟦X⟧)) = 1 / 3 := by
  rw [coeff_formalLog_one_add_X]
  norm_num

/-- The coefficient of `X ^ 2` in the logarithm of `1 + X ^ 2` is `1`. -/
theorem coeff_two_formalLog_one_add_X_sq : coeff 2 (formalLog (1 + X ^ 2 : ℚ⟦X⟧)) = 1 := by
  rw [formalLog, coeff_mk, add_sub_cancel_left, Finset.sum_range_succ, Finset.sum_range_one]
  simp [← pow_mul, coeff_X_pow]

/-- The first coefficient of the logarithm of a series `1 + a X + ⋯` is `a`. -/
theorem coeff_one_formalLog {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) :
    coeff 1 (formalLog f) = coeff 1 f := by
  rw [formalLog_eq_logOf hf, coeff_one_logOf hf]

/-- The second coefficient of the logarithm of a series `1 + a X + b X ^ 2 + ⋯` is
`b - a ^ 2 / 2`. -/
theorem coeff_two_formalLog {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) :
    coeff 2 (formalLog f) = coeff 2 f - coeff 1 f ^ 2 / 2 := by
  have h := two_mul_coeff_two_logOf hf
  rw [formalLog_eq_logOf hf]
  linear_combination h / 2

/-- The Alexander polynomial `t - 1 + t⁻¹` of the trefoil at `t = e ^ X` is the series
`e ^ X - 1 + e ^ (-X) = 1 + X ^ 2 + ⋯`; its logarithm begins with `X ^ 2`. -/
theorem coeff_formalLog_exp_sub_one_add_exp_neg :
    coeff 1 (formalLog (exp ℚ - 1 + rescale (-1 : ℚ) (exp ℚ))) = 0 ∧
      coeff 2 (formalLog (exp ℚ - 1 + rescale (-1 : ℚ) (exp ℚ))) = 1 := by
  have hf : constantCoeff (exp ℚ - 1 + rescale (-1 : ℚ) (exp ℚ)) = 1 := by
    rw [map_add, map_sub, constantCoeff_exp, map_one, sub_self, zero_add,
      ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
  rw [coeff_one_formalLog hf, coeff_two_formalLog hf]
  simp only [map_add, map_sub, coeff_rescale, coeff_exp, coeff_one]
  norm_num [Nat.factorial]

/-- The logarithmic derivative: the logarithm `L` of a series `f` with constant coefficient
`1` satisfies `f * L' = f'`. With the vanishing of its constant term this determines `L`. -/
theorem mul_derivative_formalLog {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) :
    f * d⁄dX ℚ (formalLog f) = d⁄dX ℚ f := by
  rw [formalLog_eq_logOf hf]
  exact mul_derivative_logOf hf

/-- A series without constant term whose derivative, multiplied by `f`, is the derivative of
`f` is the logarithm of `f`. -/
theorem eq_formalLog_of_mul_derivative {f L : ℚ⟦X⟧} (hf : constantCoeff f = 1)
    (hL : constantCoeff L = 0) (h : f * d⁄dX ℚ L = d⁄dX ℚ f) : L = formalLog f := by
  have hf0 : f ≠ 0 := fun h0 => by simp [h0] at hf
  refine derivative.ext (mul_left_cancel₀ hf0 ?_) ?_
  · rw [h, mul_derivative_formalLog hf]
  · rw [hL, constantCoeff_formalLog]

/-- The logarithm of the exponential series `e ^ (a X)` is `a X`. -/
theorem formalLog_rescale_exp (a : ℚ) : formalLog (rescale a (exp ℚ)) = C a * X := by
  have hf : constantCoeff (rescale a (exp ℚ)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, pow_zero, one_mul,
      coeff_zero_eq_constantCoeff_apply, constantCoeff_exp]
  refine (eq_formalLog_of_mul_derivative hf (by simp) ?_).symm
  rw [derivative_rescale, derivative_exp, Derivation.leibniz, derivative_C, derivative_X]
  simp [mul_comm]

/-- The logarithm of the exponential series is `X`. -/
theorem formalLog_exp : formalLog (exp ℚ) = X := by
  have h := formalLog_rescale_exp 1
  rwa [rescale_one, RingHom.id_apply, map_one, one_mul] at h

/-- The logarithm of a product of two series with constant coefficient `1` is the sum of
their logarithms. -/
theorem formalLog_mul {f g : ℚ⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    formalLog (f * g) = formalLog f + formalLog g := by
  have hfg : constantCoeff (f * g) = 1 := by rw [map_mul, hf, hg, mul_one]
  refine (eq_formalLog_of_mul_derivative hfg ?_ ?_).symm
  · rw [map_add, constantCoeff_formalLog, constantCoeff_formalLog, add_zero]
  · have h1 := mul_derivative_formalLog hf
    have h2 := mul_derivative_formalLog hg
    rw [map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    linear_combination g * h1 + f * h2

/-- The exponential of the logarithm of a series with constant coefficient `1` is the
series. -/
theorem exp_subst_formalLog {f : ℚ⟦X⟧} (hf : constantCoeff f = 1) :
    (exp ℚ).subst (formalLog f) = f := by
  rw [formalLog_eq_logOf hf]
  exact exp_subst_logOf hf

/-- On a constant series the finite sums of the definition give `0`: for a constant other
than `1` this is the stated value outside the domain of the logarithm. -/
theorem formalLog_C (c : ℚ) : formalLog (C c : ℚ⟦X⟧) = 0 := by
  ext m
  rw [formalLog, coeff_mk, map_zero]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hm : m ≠ 0 := fun h => by simp [h] at hj
  rw [← map_one (C (R := ℚ)), ← map_sub, ← map_pow, coeff_C, if_neg hm, mul_zero]

/-- Every power series over the rational numbers lies in the graded completion of `ℚ` along the
powers of the unit ideal, which is the power series ring `ℚ⟦X⟧`. -/
theorem mem_gradedCompletion_rat (f : ℚ⟦X⟧) :
    f ∈ GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i := by
  intro d
  have h : (⊤ : Submodule ℚ ℚ) ^ d = ⊤ := by
    rw [← Ideal.one_eq_top, one_pow]
  change coeff d f ∈ (⊤ : Submodule ℚ ℚ) ^ d
  rw [h]
  exact Submodule.mem_top

/-- The formal logarithm of a rational power series is the logarithm of the graded completion
(`GradedCompletion.log`) in the power series ring `ℚ⟦X⟧`, the graded completion of `ℚ` along
the powers of the unit ideal: the two definitions give the same series, for every `f`. -/
theorem formalLog_eq_gradedCompletion_log (f : ℚ⟦X⟧) :
    formalLog f =
      ((GradedCompletion.log
        (⟨f, mem_gradedCompletion_rat f⟩ : GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i) :
          GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i) : ℚ⟦X⟧) := by
  ext m
  simp [formalLog, GradedCompletion.log, coeff_mk]

end PowerSeries.FormalLog.Sanity
