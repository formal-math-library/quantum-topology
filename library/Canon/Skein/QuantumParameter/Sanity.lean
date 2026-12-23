import Canon.Skein.QuantumParameter

/-!
# The quantum parameter: tests

Its coefficients, its value `-1` at `h = 0`, its fourth power `e^h`, its inverse, and the
agreement of the two forms of the skein relation: `A = -t` with `t = e^(h/4)`.
-/

noncomputable section

open PowerSeries

namespace Skein

namespace QuantumParameterSanity

/-- The coefficient of `hⁿ` is `-(1/4)ⁿ / n!`. -/
theorem coeff_quantumParameter (n : ℕ) :
    coeff n (quantumParameter : PowerSeries ℂ) = -((1 / 4 : ℂ) ^ n / n.factorial) := by
  simp [quantumParameter, coeff_rescale, coeff_exp, div_eq_mul_inv]

/-- At `h = 0` the parameter is `-1`. -/
theorem constantCoeff_quantumParameter :
    constantCoeff (quantumParameter : PowerSeries ℂ) = -1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_quantumParameter]
  simp

/-- The coefficient of `h` is `-1/4`. -/
theorem coeff_one_quantumParameter :
    coeff 1 (quantumParameter : PowerSeries ℂ) = -(1 / 4) := by
  rw [coeff_quantumParameter]
  simp

/-- The fourth power is `e^h`. -/
theorem quantumParameter_pow_four : (quantumParameter : PowerSeries ℂ) ^ 4 = exp ℂ := by
  show (-rescale (1 / 4 : ℂ) (exp ℂ)) ^ 4 = exp ℂ
  rw [show (-rescale (1 / 4 : ℂ) (exp ℂ)) ^ 4 =
    (rescale (1 / 4 : ℂ) (exp ℂ) * rescale (1 / 4 : ℂ) (exp ℂ)) *
      (rescale (1 / 4 : ℂ) (exp ℂ) * rescale (1 / 4 : ℂ) (exp ℂ)) by ring,
    exp_mul_exp_eq_exp_add, exp_mul_exp_eq_exp_add]
  norm_num [rescale_one]

/-- The inverse is `-e^(-h/4)`: at first order `-1 + h/4`. -/
theorem inv_quantumParameter :
    constantCoeff ((quantumParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = -1 ∧
      coeff 1 ((quantumParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) = 1 / 4 := by
  constructor
  · show constantCoeff (-rescale (-(1 / 4) : ℂ) (exp ℂ)) = -1
    simp [← coeff_zero_eq_constantCoeff, coeff_rescale, coeff_exp]
  · show coeff 1 (-rescale (-(1 / 4) : ℂ) (exp ℂ)) = 1 / 4
    simp [coeff_rescale, coeff_exp]

/-- The value `-(A² + A⁻²)` of a trivial circle is `-2` at `h = 0`. -/
theorem circle_value_constantCoeff :
    constantCoeff (-((quantumParameter : PowerSeries ℂ) ^ 2 +
      ((quantumParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) ^ 2)) = -2 := by
  rw [map_neg, map_add, map_pow, map_pow, constantCoeff_quantumParameter, inv_quantumParameter.1]
  norm_num

/-- The parameter is not a constant, so differs from `-1` and from its inverse. -/
theorem quantumParameter_ne :
    (quantumParameter : PowerSeries ℂ) ≠ -1 ∧ quantumParameter⁻¹ ≠ quantumParameter := by
  constructor
  · intro h
    have := congrArg (coeff 1) h
    rw [coeff_one_quantumParameter] at this
    norm_num at this
  · intro h
    have := congrArg (fun u : (PowerSeries ℂ)ˣ => coeff 1 (u : PowerSeries ℂ)) h
    simp only [coeff_one_quantumParameter, inv_quantumParameter.2] at this
    norm_num at this

/-- The relation `L + t L₀ + t⁻¹ L∞ = 0` with `t = e^(h/4)` is the bracket relation
`L = A L₀ + A⁻¹ L∞`. -/
theorem skein_relation_iff {M : Type*} [AddCommGroup M] [Module (PowerSeries ℂ) M]
    (l l₀ l₁ : M) :
    l = (quantumParameter : PowerSeries ℂ) • l₀ +
        ((quantumParameter⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) • l₁ ↔
      l + rescale (1 / 4 : ℂ) (exp ℂ) • l₀ + rescale (-(1 / 4) : ℂ) (exp ℂ) • l₁ = 0 := by
  show l = (-rescale (1 / 4 : ℂ) (exp ℂ)) • l₀ + (-rescale (-(1 / 4) : ℂ) (exp ℂ)) • l₁ ↔ _
  rw [neg_smul, neg_smul, ← neg_add, eq_neg_iff_add_eq_zero, add_assoc]

/-- The source's `s = t ^ 2` is `A ^ 2`, so a trivial circle is `-(A² + A⁻²)` in both forms. -/
theorem sq_quantumParameter :
    (quantumParameter : PowerSeries ℂ) ^ 2 = rescale (1 / 4 : ℂ) (exp ℂ) ^ 2 := by
  show (-rescale (1 / 4 : ℂ) (exp ℂ)) ^ 2 = _
  rw [neg_sq]

end QuantumParameterSanity

end Skein

end
