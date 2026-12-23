import Canon.Analysis.SpecialFunctions.Dilogarithm.Core.Sanity
import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Published3.VolumeConjecture.FiveTwo

/-!
# Tests for Kashaev's formula for the knot `5₂`

The sum has the values `1`, `7`, the determinant of the knot, and `18 - 5 ω` for the first three
orders. The stationary points of the potential satisfy Kashaev's two algebraic equations.
-/

namespace Published3.FiveTwoSanity

open Complex ComplexConjugate

/-- For `N = 1` the invariant is `1`. -/
theorem fiveTwoSum_one : fiveTwoSum 1 1 = 1 := by
  simp [fiveTwoSum, qPochhammerSelf]

/-- For `N = 2` the invariant is the determinant `7` of the knot. -/
theorem fiveTwoSum_two : fiveTwoSum (-1) 2 = 7 := by
  simp [fiveTwoSum, Finset.sum_range_succ, qPochhammerSelf]
  norm_num

/-- For `N = 3` the invariant is `18 - 5 ω`. -/
theorem fiveTwoSum_three {ω : ℂ} (h : ω ^ 2 + ω + 1 = 0) : fiveTwoSum ω 3 = 18 - 5 * ω := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * h
  have hc : conj ω = ω ^ 2 := by
    rw [← inv_eq_conj (norm_eq_one_of_pow_eq_one h3 (by norm_num))]
    exact inv_eq_of_mul_eq_one_right (by linear_combination h3)
  have h0 : qPochhammerSelf ω 0 = 1 := by simp [qPochhammerSelf]
  have h1 : qPochhammerSelf ω 1 = 1 - ω := by simp [qPochhammerSelf]
  have h2 : qPochhammerSelf ω 2 = 3 := by
    simp only [qPochhammerSelf, Finset.prod_Icc_succ_top one_le_two, Finset.Icc_self,
      Finset.prod_singleton, pow_one]
    linear_combination h3 - h
  have h4 : (1 - ω ^ 2)⁻¹ = (1 - ω) / 3 :=
    inv_eq_of_mul_eq_one_right (by linear_combination (h3 - h) / 3)
  have h5 : (ω ^ 2)⁻¹ = ω := inv_eq_of_mul_eq_one_right (by linear_combination h3)
  have h6 : ω ^ 6 = 1 := by linear_combination (ω ^ 3 + 1) * h3
  simp only [fiveTwoSum, Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, map_one,
    map_sub, map_ofNat, hc, div_eq_mul_inv, h4]
  norm_num [h5, h3, h6]
  linear_combination (1 - ω / 3) * h3

/-- The derivative of the potential in the first variable. -/
theorem hasDerivAt_left {z u : ℂ} (hz : z ∈ slitPlane) (hz' : 1 - z ∈ slitPlane) :
    HasDerivAt (fun z => fiveTwoPotential z u) ((log u - 2 * log (1 - z)) / z) z := by
  have h := hasDerivAt_dilog_of_one_sub_mem_slitPlane (slitPlane_ne_zero hz) hz'
  have h' := ((h.const_mul 2).add_const (dilog (1 / u))).add
    ((hasDerivAt_log hz).mul_const (log u))
  exact (h'.sub_const ((Real.pi : ℂ) ^ 2 / 2)).congr_deriv (by ring)

/-- The derivative of the potential in the second variable. -/
theorem hasDerivAt_right {z u : ℂ} (hu : u ∈ slitPlane) (hu' : 1 - 1 / u ∈ slitPlane) :
    HasDerivAt (fun u => fiveTwoPotential z u) ((log z + log (1 - 1 / u)) / u) u := by
  have hu0 := slitPlane_ne_zero hu
  have h := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (one_div_ne_zero hu0) hu').comp u
    ((hasDerivAt_inv hu0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => one_div x))
  have h' := (h.const_add (2 * dilog z)).add ((hasDerivAt_log hu).const_mul (log z))
  exact (h'.sub_const ((Real.pi : ℂ) ^ 2 / 2)).congr_deriv (by field_simp; ring)

/-- **The stationary points of the potential** satisfy `u + z = u z` and `u = (1 - z) ^ 2`. -/
theorem stationary {z u : ℂ} (hz : z ∈ slitPlane) (hz' : 1 - z ∈ slitPlane) (hu : u ∈ slitPlane)
    (hu' : 1 - 1 / u ∈ slitPlane) (h : deriv (fun z => fiveTwoPotential z u) z = 0)
    (h' : deriv (fun u => fiveTwoPotential z u) u = 0) : u + z = u * z ∧ u = (1 - z) ^ 2 := by
  have hu0 := slitPlane_ne_zero hu
  have hz0 := slitPlane_ne_zero hz
  rw [(hasDerivAt_left hz hz').deriv, div_eq_zero_iff, or_iff_left hz0, sub_eq_zero] at h
  rw [(hasDerivAt_right hu hu').deriv, div_eq_zero_iff, or_iff_left hu0] at h'
  constructor
  · have e := congrArg exp h'
    rw [exp_add, exp_log hz0, exp_log (slitPlane_ne_zero hu'), exp_zero] at e
    field_simp at e
    linear_combination -e
  · rw [← exp_log hu0, h, two_mul, exp_add, exp_log (slitPlane_ne_zero hz'), sq]

/-- At `z = u = 1`, where the summand of the double sum is `1`, the potential vanishes. -/
theorem fiveTwoPotential_one_one : fiveTwoPotential 1 1 = 0 := by
  simp only [fiveTwoPotential, div_one, DilogarithmCoreSanity.dilog_one, log_one, mul_zero]
  push_cast
  ring

end Published3.FiveTwoSanity
