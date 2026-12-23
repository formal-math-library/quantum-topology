/-
Tests for the law of Biot and Savart.
-/
import Canon.Published3.Knot.BiotSavart
import Canon.Published3.Knot.GaussLinkingIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Tests for `Published3.biotSavartDensity` and `Published3.biotSavartField`

* The scalar product with the tangent vector of a second curve is the integrand of the linking
  integral of Gauss, and the integral of the field over a second curve is its linking integral.
* The field of a straight wire and the field in the centre of a circle.
* The vector is perpendicular to the chord and to the tangent vector, and it vanishes in front of
  and behind the curve.
-/

namespace Published3.BiotSavartSanity

open Real

/-- Property. The scalar product with the tangent vector of a second curve `A` is the integrand of
the linking integral of Gauss. -/
theorem inner_biotSavartDensity (A B : ℝ → EuclideanSpace ℝ (Fin 3)) (s t : ℝ) :
    inner ℝ (biotSavartDensity B t (A s)) (deriv A s) = gaussLinkingDensity A B s t := by
  rw [biotSavartDensity, gaussLinkingDensity, inner_smul_left, Matrix.det_fin_three,
    PiLp.inner_apply, Fin.sum_univ_three]
  simp [cross_apply]
  ring

/-- The derivative of a curve in `ℝ³` that is given by its coordinates. -/
private theorem hasDerivAt_vec {f g h : ℝ → ℝ} {f' g' h' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) (hh : HasDerivAt h h' t) :
    HasDerivAt (fun t => (!₂[f t, g t, h t] : EuclideanSpace ℝ (Fin 3))) !₂[f', g', h'] t := by
  have hd : HasDerivAt (fun t => ![f t, g t, h t]) ![f', g', h'] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i; exacts [hf, hg, hh]
  exact (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ).symm.hasFDerivAt.comp_hasDerivAt t hd

/-- Value. For a current up the third axis the field at the point `(1, 0, 0)` points in the
direction of the second axis: it runs around the wire counterclockwise. -/
theorem biotSavartDensity_line (t : ℝ) :
    biotSavartDensity (fun t => !₂[0, 0, t]) t !₂[1, 0, 0] = !₂[0, (√(1 + t ^ 2) ^ 3)⁻¹, 0] := by
  have h := (hasDerivAt_vec (hasDerivAt_const t 0) (hasDerivAt_const t 0) (hasDerivAt_id t)).deriv
  have h' : deriv (fun t : ℝ => (!₂[0, 0, t] : EuclideanSpace ℝ (Fin 3))) t = !₂[0, 0, 1] := h
  rw [biotSavartDensity, h', EuclideanSpace.norm_eq]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three, cross_apply]

/-- Value. For a current around the unit circle of a plane the field in the centre is perpendicular
to the plane. -/
theorem biotSavartDensity_circle (t : ℝ) :
    biotSavartDensity (fun t => !₂[cos t, sin t, 0]) t 0 = !₂[0, 0, 1] := by
  have h : deriv (fun t : ℝ => (!₂[cos t, sin t, 0] : EuclideanSpace ℝ (Fin 3))) t =
      !₂[-sin t, cos t, 0] :=
    (hasDerivAt_vec (hasDerivAt_cos t) (hasDerivAt_sin t) (hasDerivAt_const t 0)).deriv
  have h1 : ‖(0 : EuclideanSpace ℝ (Fin 3)) - !₂[cos t, sin t, 0]‖ = 1 := by
    rw [zero_sub, norm_neg, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_three]
  rw [biotSavartDensity, h, h1]
  ext i
  fin_cases i <;> simp [cross_apply]
  nlinarith [sin_sq_add_cos_sq t]

/-- Value. In the centre of a circle of radius one the field of a current of strength `j` is
`μ j / 2`, perpendicular to the plane of the circle. -/
theorem biotSavartField_circle (μ j : ℝ) :
    biotSavartField μ j (fun t => !₂[cos (2 * π * t), sin (2 * π * t), 0]) 0 =
      !₂[0, 0, μ * j / 2] := by
  have h (t : ℝ) : biotSavartDensity (fun t => !₂[cos (2 * π * t), sin (2 * π * t), 0]) t 0 =
      !₂[0, 0, 2 * π] := by
    have h0 := (hasDerivAt_id t).const_mul (2 * π)
    have h1 : deriv (fun t : ℝ => (!₂[cos (2 * π * t), sin (2 * π * t), 0] :
        EuclideanSpace ℝ (Fin 3))) t =
          !₂[-sin (2 * π * t) * (2 * π * 1), cos (2 * π * t) * (2 * π * 1), 0] :=
      (hasDerivAt_vec h0.cos h0.sin (hasDerivAt_const t 0)).deriv
    have h2 : ‖(0 : EuclideanSpace ℝ (Fin 3)) - !₂[cos (2 * π * t), sin (2 * π * t), 0]‖ = 1 := by
      rw [zero_sub, norm_neg, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_three]
    rw [biotSavartDensity, h1, h2]
    ext i
    fin_cases i <;> simp [cross_apply]
    linear_combination 2 * π * sin_sq_add_cos_sq (2 * π * t)
  simp only [biotSavartField, h, intervalIntegral.integral_const, sub_zero, one_smul]
  ext i
  fin_cases i <;> simp
  field_simp
  norm_num

/-- Property. The field of a current of strength `j` along `B` has the integral `μ j` times the
linking integral over every curve `A` that does not meet `B`. -/
theorem integral_biotSavartField (μ j : ℝ) {A B : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hB : ContDiff ℝ 1 B) (h : ∀ s t, A s ≠ B t) :
    ∫ s in (0 : ℝ)..1, inner ℝ (biotSavartField μ j B (A s)) (deriv A s) =
      μ * j * gaussLinkingIntegral A B := by
  have key (s : ℝ) : inner ℝ (biotSavartField μ j B (A s)) (deriv A s) =
      μ * j / (4 * π) * ∫ t in (0 : ℝ)..1, gaussLinkingDensity A B s t := by
    have hc : Continuous fun t => biotSavartDensity B t (A s) := by
      have h1 : Continuous fun t => (A s - B t) := continuous_const.sub hB.continuous
      have h2 : Continuous (deriv B) := hB.continuous_deriv le_rfl
      refine ((h1.norm.pow 3).inv₀ fun t => ?_).smul ?_
      · exact pow_ne_zero 3 (norm_ne_zero_iff.2 (sub_ne_zero.2 (h s t)))
      · refine (PiLp.continuous_toLp 2 fun _ : Fin 3 => ℝ).comp ?_
        simp only [cross_apply]
        fun_prop
    rw [biotSavartField, inner_smul_left, real_inner_comm]
    have h3 := (innerSL ℝ (deriv A s)).intervalIntegral_comp_comm
      (hc.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    simp only [innerSL_apply_apply] at h3
    rw [← h3]
    refine congrArg _ (intervalIntegral.integral_congr fun t _ => ?_)
    rw [← inner_biotSavartDensity, real_inner_comm]
  simp only [key, intervalIntegral.integral_const_mul, gaussLinkingIntegral]
  ring

/-- Property. The vector is perpendicular to the chord and to the tangent vector. -/
theorem inner_biotSavartDensity_eq_zero (B : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (biotSavartDensity B t x) (x - B t) = 0 ∧
      inner ℝ (biotSavartDensity B t x) (deriv B t) = 0 := by
  constructor <;>
  · rw [biotSavartDensity, inner_smul_left, PiLp.inner_apply, Fin.sum_univ_three]
    simp [cross_apply]
    right
    ring

/-- Value. The vector vanishes at the points of the tangent line. -/
theorem biotSavartDensity_tangent (B : ℝ → EuclideanSpace ℝ (Fin 3)) (t c : ℝ) :
    biotSavartDensity B t (B t + c • deriv B t) = 0 := by
  rw [biotSavartDensity, add_sub_cancel_left]
  simp

end Published3.BiotSavartSanity
