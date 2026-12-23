/-
Tests for the Kähler potential of the Fubini–Study metric.
-/
import Canon.Published3.Complex.FubiniStudyPotential
import Canon.Published3.Riemannian.FubiniStudyMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Tests for `Published3.fubiniStudyPotential`

* Link: the second derivatives of the function in the directions `v, w` and `i v, i w` add up to
  four times the Fubini–Study metric (`fubiniStudyMetric_eq`).
* Values: it vanishes at the origin only (`fubiniStudyPotential_eq_zero_iff`).
* In the coordinate `1 / z` around infinity it changes by the function `- 2 log |z|`, which does not
  change the metric (`fubiniStudyPotential_inv`).
-/

namespace Published3

open Complex

/-- Value. The potential vanishes at the origin only. -/
theorem fubiniStudyPotential_eq_zero_iff (z : ℂ) : fubiniStudyPotential z = 0 ↔ z = 0 := by
  have h := sq_nonneg ‖z‖
  rw [fubiniStudyPotential, Real.log_eq_zero]
  constructor
  · rintro (h1 | h1 | h1)
    · linarith
    · exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
    · linarith
  · rintro rfl
    simp

/-- Property. In the coordinate `1 / z` around infinity the potential is the same up to the function
`2 log |z|`. -/
theorem fubiniStudyPotential_inv {z : ℂ} (hz : z ≠ 0) :
    fubiniStudyPotential z⁻¹ = fubiniStudyPotential z - 2 * Real.log ‖z‖ := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h2 : 2 * Real.log ‖z‖ = Real.log (‖z‖ ^ 2) := by simp
  rw [fubiniStudyPotential, fubiniStudyPotential, h2,
    ← Real.log_div (by positivity) (by positivity), norm_inv]
  congr 1
  field_simp
  ring

/-- The first derivatives of the potential. -/
private theorem fderiv_apply (z w : ℂ) :
    fderiv ℝ fubiniStudyPotential z w = 2 * (inner ℝ w z * (1 + ‖z‖ ^ 2)⁻¹) := by
  have h : HasFDerivAt (fun z : ℂ => 1 + ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
  refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L w) (h.log (by positivity)).fderiv).trans ?_
  rw [real_inner_comm z w]
  simp
  ring

/-- The second derivatives of the potential. -/
private theorem fderiv_fderiv (z v w : ℂ) :
    fderiv ℝ (fun x => fderiv ℝ fubiniStudyPotential x w) z v =
      2 * inner ℝ w v / (1 + ‖z‖ ^ 2) -
        4 * inner ℝ z v * inner ℝ w z / (1 + ‖z‖ ^ 2) ^ 2 := by
  have h0 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h : HasFDerivAt (fun z : ℂ => 1 + ‖z‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_add 1
  have h1 := ((innerSL ℝ w).hasFDerivAt.mul ((hasDerivAt_inv h0).comp_hasFDerivAt z h)).const_mul 2
  rw [funext fun x => fderiv_apply x w]
  refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h1.fderiv).trans ?_
  simp
  field_simp
  ring

/-- Link. The Fubini–Study metric has this function as Kähler potential. -/
theorem fubiniStudyMetric_eq (z v w : ℂ) :
    4 * fubiniStudyMetric z v w =
      fderiv ℝ (fun x => fderiv ℝ fubiniStudyPotential x w) z v +
        fderiv ℝ (fun x => fderiv ℝ fubiniStudyPotential x (I * w)) z (I * v) := by
  have h0 : 1 + ‖z‖ ^ 2 ≠ 0 := by positivity
  have h1 : fubiniStudyMetric z v w = inner ℝ v w / (1 + ‖z‖ ^ 2) ^ 2 := by
    rw [fubiniStudyMetric, div_eq_inv_mul]
    rfl
  rw [fderiv_fderiv, fderiv_fderiv, h1]
  field_simp
  simp only [Complex.inner, ← normSq_eq_norm_sq, normSq_apply, map_mul, mul_re, mul_im, conj_re,
    conj_im, I_re, I_im]
  ring

end Published3
