import Canon.Published3.Riemannian.FubiniStudyMetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Tests for `Published3.fubiniStudyMetric`

* Values: at the origin the metric is the flat one; the area of the sphere is `π`.
* Properties: the metric is smooth and positive definite; it is invariant under the inversion
  `z ↦ 1 / z` and under the rotations `z ↦ (z - a) / (1 + ā z)`; four times the metric is the metric
  of the unit sphere of `ℂ × ℝ`, read in the stereographic projection.
-/

namespace Published3

namespace FubiniStudyMetricSanity

open Complex MeasureTheory Set Filter
open scoped ComplexConjugate ContDiff Topology

/-- The value of the metric on two tangent vectors. -/
private theorem apply_eq (z v w : ℂ) :
    fubiniStudyMetric z v w = inner ℝ v w / (1 + ‖z‖ ^ 2) ^ 2 := by
  rw [fubiniStudyMetric, div_eq_inv_mul]
  rfl

/-- Value. At the origin the metric is the flat one. -/
theorem fubiniStudyMetric_zero (v w : ℂ) : fubiniStudyMetric 0 v w = inner ℝ v w := by
  simp [apply_eq]

/-- Property. The metric is positive definite. -/
theorem fubiniStudyMetric_pos (z : ℂ) {v : ℂ} (hv : v ≠ 0) : 0 < fubiniStudyMetric z v v := by
  rw [apply_eq, real_inner_self_eq_norm_sq]
  have := norm_pos_iff.2 hv
  positivity

/-- Property. The metric is smooth. -/
theorem contDiff_fubiniStudyMetric (v w : ℂ) : ContDiff ℝ ∞ fun z => fubiniStudyMetric z v w := by
  simp_rw [apply_eq]
  exact contDiff_const.div ((contDiff_const.add (contDiff_norm_sq ℝ)).pow 2) fun z => by positivity

private theorem inner_mul_mul (c v w : ℂ) : inner ℝ (c * v) (c * w) = ‖c‖ ^ 2 * inner ℝ v w := by
  rw [← normSq_eq_norm_sq, normSq_apply]
  simp only [Complex.inner, map_mul, mul_re, mul_im, conj_re, conj_im]
  ring

/-- Property. The metric is invariant under the inversion `z ↦ 1 / z`, so it has the same expression
in the coordinate `1 / z` around infinity. -/
theorem fubiniStudyMetric_inv {z : ℂ} (hz : z ≠ 0) (v w : ℂ) :
    fubiniStudyMetric z⁻¹ (deriv Inv.inv z * v) (deriv Inv.inv z * w) =
      fubiniStudyMetric z v w := by
  have h : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [apply_eq, apply_eq, inner_mul_mul, deriv_inv, norm_neg, norm_inv, norm_inv, norm_pow]
  field_simp
  ring

/-- Property. The metric is invariant under the rotation `z ↦ (z - a) / (1 + ā z)` of the sphere,
which takes the point `a` to the origin. -/
theorem fubiniStudyMetric_rotation {a z : ℂ} (h : 1 + conj a * z ≠ 0) (v w : ℂ) :
    fubiniStudyMetric ((z - a) / (1 + conj a * z))
      (deriv (fun u => (u - a) / (1 + conj a * u)) z * v)
      (deriv (fun u => (u - a) / (1 + conj a * u)) z * w) = fubiniStudyMetric z v w := by
  have h1 : HasDerivAt (fun u : ℂ => u - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun u : ℂ => 1 + conj a * u) (conj a * 1) z :=
    ((hasDerivAt_id z).const_mul (conj a)).const_add 1
  have h3 : ‖1 + conj a * z‖ ^ 2 + ‖z - a‖ ^ 2 = (1 + ‖a‖ ^ 2) * (1 + ‖z‖ ^ 2) := by
    simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, add_re, add_im, one_re, one_im,
      mul_re, mul_im, conj_re, conj_im]
    ring
  have h4 : 1 * (1 + conj a * z) - (z - a) * (conj a * 1) = ((1 + ‖a‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    rw [← conj_mul']
    ring
  have h5 : 0 < ‖1 + conj a * z‖ := norm_pos_iff.2 h
  have h7 : deriv (fun u => (u - a) / (1 + conj a * u)) z =
      ((1 + ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + conj a * z) ^ 2 := h4 ▸ (h1.div h2 h).deriv
  rw [apply_eq, apply_eq, inner_mul_mul, h7, norm_div, norm_div, norm_real, norm_pow,
    Real.norm_of_nonneg (by positivity)]
  have h6 : 1 + (‖z - a‖ / ‖1 + conj a * z‖) ^ 2 =
      (1 + ‖a‖ ^ 2) * (1 + ‖z‖ ^ 2) / ‖1 + conj a * z‖ ^ 2 := by
    rw [← h3, add_div, div_self (pow_ne_zero 2 h5.ne'), div_pow]
  rw [h6]
  field_simp

/-- Property. Four times the metric is the metric of the unit sphere in `ℂ × ℝ`: it is the pullback
of the Euclidean metric under the inverse of the stereographic projection from the north pole. -/
theorem inner_stereographic (z v w : ℂ) :
    inner ℝ (fderiv ℝ (fun u : ℂ => (2 / (‖u‖ ^ 2 + 1)) • u) z v)
        (fderiv ℝ (fun u : ℂ => (2 / (‖u‖ ^ 2 + 1)) • u) z w) +
      fderiv ℝ (fun u : ℂ => (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1)) z v *
        fderiv ℝ (fun u : ℂ => (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1)) z w =
      4 * fubiniStudyMetric z v w := by
  have hn : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
  have h1 : HasFDerivAt (fun u : ℂ => ‖u‖ ^ 2) (2 • innerSL ℝ z) z :=
    (hasStrictFDerivAt_norm_sq z).hasFDerivAt
  have h2 : HasDerivAt (fun x : ℝ => x + 1) 1 (‖z‖ ^ 2) := (hasDerivAt_id _).add_const 1
  have h3 : HasDerivAt (fun x : ℝ => x - 1) 1 (‖z‖ ^ 2) := (hasDerivAt_id _).sub_const 1
  have h4 := (((hasDerivAt_const (‖z‖ ^ 2) (2 : ℝ)).div h2 hn).comp_hasFDerivAt z h1).smul
    (hasFDerivAt_id z)
  have h5 := (h3.div h2 hn).comp_hasFDerivAt z h1
  have e1 : ∀ v, fderiv ℝ (fun u : ℂ => (2 / (‖u‖ ^ 2 + 1)) • u) z v =
      (2 / (‖z‖ ^ 2 + 1)) • v + (-4 * inner ℝ z v / (‖z‖ ^ 2 + 1) ^ 2) • z := by
    intro v
    refine (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) h4.fderiv).trans ?_
    change (2 / (‖z‖ ^ 2 + 1)) • v + ((0 * (‖z‖ ^ 2 + 1) - 2 * 1) / (‖z‖ ^ 2 + 1) ^ 2 *
      (2 • inner ℝ z v)) • z = _
    congr 2
    simp
    ring
  have e2 : ∀ v, fderiv ℝ (fun u : ℂ => (‖u‖ ^ 2 - 1) / (‖u‖ ^ 2 + 1)) z v =
      4 * inner ℝ z v / (‖z‖ ^ 2 + 1) ^ 2 := by
    intro v
    refine (congrArg (fun L : ℂ →L[ℝ] ℝ => L v) h5.fderiv).trans ?_
    change (1 * (‖z‖ ^ 2 + 1) - (‖z‖ ^ 2 - 1) * 1) / (‖z‖ ^ 2 + 1) ^ 2 * (2 • inner ℝ z v) = _
    simp
    ring
  rw [e1, e1, e2, e2, apply_eq, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
  rw [real_inner_comm z v]
  field_simp
  ring

/-- Value. The area of the sphere is `π`: the area element in the coordinate `z` is the square root
of the determinant of the metric. -/
theorem area_fubiniStudyMetric :
    ∫ z : ℂ, √(fubiniStudyMetric z 1 1 * fubiniStudyMetric z I I - fubiniStudyMetric z 1 I ^ 2) =
      Real.pi := by
  have h : ∀ z : ℂ, √(fubiniStudyMetric z 1 1 * fubiniStudyMetric z I I -
      fubiniStudyMetric z 1 I ^ 2) = ((1 + ‖z‖ ^ 2) ^ 2)⁻¹ := by
    intro z
    have h1 : inner ℝ (1 : ℂ) I = 0 := by simp [Complex.inner]
    rw [apply_eq, apply_eq, apply_eq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, h1,
      norm_one, norm_I, one_pow, zero_div, zero_pow two_ne_zero, sub_zero, one_div,
      Real.sqrt_mul_self (by positivity)]
  have h2 : ∫ r in Ioi (0 : ℝ), r * ((1 + r ^ 2) ^ 2)⁻¹ = 1 / 2 := by
    have h3 : ∀ r ∈ Ici (0 : ℝ), HasDerivAt (fun r : ℝ => -(2 * (1 + r ^ 2))⁻¹)
        (r * ((1 + r ^ 2) ^ 2)⁻¹) r := by
      intro r _
      have h4 : HasDerivAt (fun r : ℝ => 2 * (1 + r ^ 2)) (2 * (2 * r)) r := by
        simpa using ((hasDerivAt_pow 2 r).const_add 1).const_mul 2
      refine (h4.inv (by positivity)).neg.congr_deriv ?_
      field_simp
    have h5 : Tendsto (fun r : ℝ => -(2 * (1 + r ^ 2))⁻¹) atTop (𝓝 (-0)) :=
      (tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_left _ 1
        (tendsto_pow_atTop two_ne_zero)).const_mul_atTop two_pos)).neg
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' h3 (fun r hr => ?_) h5]
    · norm_num
    · exact mul_nonneg (mem_Ioi.1 hr).le (by positivity)
  simp_rw [h]
  rw [integral_fun_norm_addHaar volume fun r : ℝ => ((1 + r ^ 2) ^ 2)⁻¹]
  simp only [Complex.finrank_real_complex, Nat.add_one_sub_one, pow_one, smul_eq_mul, h2,
    Measure.real, Complex.volume_ball]
  simp
  ring

end FubiniStudyMetricSanity

end Published3
