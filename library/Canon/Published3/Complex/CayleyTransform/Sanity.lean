/-
Tests for the Cayley transform.
-/
import Canon.Published3.Complex.CayleyTransform
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Bornology.BoundedOperation
import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine

/-!
# Tests for `Published3.cayleyTransform`

* Values: `i`, `0` and `1` go to `0`, `-P` and, for `P = 1`, to `-i`; infinity goes to `P`.
* Properties: the upper half-plane is mapped bijectively onto the open unit disc, the real line
  onto the unit circle without `P`, and the points below the real axis go outside the closed disc;
  the transform is holomorphic away from its pole.  It is the action on `ℂ ∪ {∞}` of the matrix
  with rows `(P, -i P)` and `(1, i)`.
-/

namespace Published3

namespace CayleyTransformSanity

open Complex Set Filter
open scoped Topology

variable (P : Circle)

/-- Value. The point `i` goes to the centre of the disc. -/
theorem cayleyTransform_I : cayleyTransform P I = 0 := by
  simp [cayleyTransform]

/-- Value. The origin goes to the point `-P` of the circle. -/
theorem cayleyTransform_zero : cayleyTransform P 0 = -P := by
  simp [cayleyTransform]

/-- Value. For `P = 1` the point `1` goes to `-i`. -/
theorem cayleyTransform_one_one : cayleyTransform 1 1 = -I := by
  have h : (1 : ℂ) + I ≠ 0 := fun h => by simpa using congrArg re h
  rw [cayleyTransform, Circle.coe_one, one_mul, div_eq_iff h]
  linear_combination I_mul_I

/-- A point other than the pole is determined by its image. -/
private theorem eq_of_cayleyTransform {z w : ℂ} (hz : z + I ≠ 0) (h : cayleyTransform P z = w) :
    w ≠ P ∧ z = I * (P + w) / (P - w) := by
  have hP : (P : ℂ) ≠ 0 := P.coe_ne_zero
  have e : P * (z - I) = w * (z + I) := by
    rw [← h, cayleyTransform]
    field_simp
  have h1 : w ≠ P := by
    rintro rfl
    have := mul_left_cancel₀ hP e
    have h2 : (2 : ℂ) * I = 0 := by linear_combination -this
    simp at h2
  refine ⟨h1, ?_⟩
  rw [eq_div_iff (sub_ne_zero.2 h1.symm)]
  linear_combination e

/-- The value at the point that is found from a given image. -/
private theorem cayleyTransform_inverse {w : ℂ} (h : w ≠ P) :
    cayleyTransform P (I * (P + w) / (P - w)) = w := by
  have hP : (P : ℂ) ≠ 0 := P.coe_ne_zero
  have h1 : (P : ℂ) - w ≠ 0 := sub_ne_zero.2 h.symm
  have e1 : I * (P + w) / (P - w) - I = 2 * I * w / (P - w) := by
    field_simp
    ring
  have e2 : I * (P + w) / (P - w) + I = 2 * I * P / (P - w) := by
    field_simp
    ring
  rw [cayleyTransform, e1, e2]
  have hI := I_ne_zero
  field_simp

/-- The squared distances of a point to `-i` and to `i` differ by four times its height. -/
private theorem sq_norm_add_I (z : ℂ) : ‖z + I‖ ^ 2 = ‖z - I‖ ^ 2 + 4 * z.im := by
  rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
  simp
  ring

/-- The image lies inside, on or outside the unit circle as the point lies above, on or below the
real axis. -/
private theorem sq_norm_cayleyTransform (z : ℂ) (h : z + I ≠ 0) :
    ‖cayleyTransform P z‖ ^ 2 = 1 - 4 * z.im / ‖z + I‖ ^ 2 := by
  have h0 : ‖z + I‖ ≠ 0 := norm_ne_zero_iff.2 h
  rw [cayleyTransform, norm_mul, Circle.norm_coe, one_mul, norm_div]
  field_simp
  linear_combination -sq_norm_add_I z

private theorem add_I_ne_zero {z : ℂ} (h : 0 ≤ z.im) : z + I ≠ 0 := fun h0 => by
  have := congrArg im h0
  simp at this
  linarith

private theorem im_inverse {w : ℂ} (h : w ≠ P) :
    (I * (P + w) / (P - w)).im = (1 - ‖w‖ ^ 2) / ‖(P : ℂ) - w‖ ^ 2 := by
  have hP : (P : ℂ) ≠ 0 := P.coe_ne_zero
  have h1 : (P : ℂ) - w ≠ 0 := sub_ne_zero.2 h.symm
  have e : I * (P + w) / (P - w) + I = 2 * I * P / (P - w) := by
    field_simp
    ring
  have h2 : I * (P + w) / (P - w) + I ≠ 0 := by
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) hP) h1
  have h3 := sq_norm_cayleyTransform P _ h2
  have h4 : ‖(P : ℂ) - w‖ ≠ 0 := norm_ne_zero_iff.2 h1
  rw [cayleyTransform_inverse P h, e] at h3
  simp only [norm_div, norm_mul, Complex.norm_ofNat, norm_I, mul_one, Circle.norm_coe] at h3
  rw [eq_div_iff (pow_ne_zero 2 h4), h3]
  field_simp
  ring

/-- The transform maps the upper half-plane bijectively onto the open unit disc. -/
theorem bijOn_upperHalfPlane :
    BijOn (cayleyTransform P) {z | 0 < z.im} (Metric.ball 0 1) := by
  refine ⟨fun z hz => ?_, fun z hz w hw h => ?_, fun w hw => ?_⟩
  · have h := sq_norm_cayleyTransform P z (add_I_ne_zero (le_of_lt hz))
    have h1 : 0 < 4 * z.im / ‖z + I‖ ^ 2 := by
      have := norm_pos_iff.2 (add_I_ne_zero (le_of_lt hz))
      have : 0 < z.im := hz
      positivity
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg (cayleyTransform P z)]
  · have h1 := eq_of_cayleyTransform P (add_I_ne_zero (le_of_lt hz)) h
    have h2 := eq_of_cayleyTransform P (add_I_ne_zero (le_of_lt hw)) rfl
    rw [h1.2, ← h2.2]
  · have hP : w ≠ P := by
      rintro rfl
      rw [mem_ball_zero_iff, Circle.norm_coe] at hw
      exact hw.false
    refine ⟨I * (P + w) / (P - w), ?_, cayleyTransform_inverse P hP⟩
    rw [mem_ball_zero_iff] at hw
    rw [mem_ofPred_eq, im_inverse P hP]
    have : 0 < ‖(P : ℂ) - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hP.symm)
    have : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    positivity

/-- The transform maps the real line bijectively onto the unit circle without the point `P`. -/
theorem bijOn_real :
    BijOn (fun x : ℝ => cayleyTransform P x) univ (Metric.sphere 0 1 \ {(P : ℂ)}) := by
  have h0 : ∀ x : ℝ, (x : ℂ) + I ≠ 0 := fun x => add_I_ne_zero (by simp)
  refine ⟨fun x _ => ⟨?_, (eq_of_cayleyTransform P (h0 x) rfl).1⟩, fun x _ y _ h => ?_,
    fun w hw => ?_⟩
  · have h := sq_norm_cayleyTransform P x (h0 x)
    rw [ofReal_im, mul_zero, zero_div, sub_zero] at h
    rw [mem_sphere_zero_iff_norm]
    nlinarith [norm_nonneg (cayleyTransform P x)]
  · have h1 := eq_of_cayleyTransform P (h0 x) h
    have h2 := eq_of_cayleyTransform P (h0 y) rfl
    exact ofReal_injective (h1.2.trans h2.2.symm)
  · have h1 := im_inverse P hw.2
    rw [mem_sphere_zero_iff_norm.1 hw.1, one_pow, sub_self, zero_div] at h1
    refine ⟨(I * (P + w) / (P - w)).re, mem_univ _, ?_⟩
    have h2 : (((I * (P + w) / (P - w)).re : ℝ) : ℂ) = I * (P + w) / (P - w) :=
      Complex.ext (by simp) (by rw [h1, ofReal_im])
    simp only [h2]
    exact cayleyTransform_inverse P hw.2

/-- A point below the real axis, other than the pole `-i`, goes outside the closed unit disc. -/
theorem one_lt_norm_cayleyTransform {z : ℂ} (hz : z.im < 0) (h : z ≠ -I) :
    1 < ‖cayleyTransform P z‖ := by
  have h0 : z + I ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left e)
  have h1 := sq_norm_cayleyTransform P z h0
  have h2 : 4 * z.im / ‖z + I‖ ^ 2 < 0 :=
    div_neg_of_neg_of_pos (by linarith) (pow_pos (norm_pos_iff.2 h0) 2)
  nlinarith [norm_nonneg (cayleyTransform P z)]

/-- The transform is holomorphic away from the pole, with derivative `2 i P / (z + i) ^ 2`. -/
theorem hasDerivAt_cayleyTransform {z : ℂ} (h : z ≠ -I) :
    HasDerivAt (cayleyTransform P) (2 * I * P / (z + I) ^ 2) z := by
  have h0 : z + I ≠ 0 := fun e => h (eq_neg_of_add_eq_zero_left e)
  have h1 := (((hasDerivAt_id z).sub_const I).div ((hasDerivAt_id z).add_const I) h0).const_mul
    (P : ℂ)
  refine h1.congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The transform tends to `P` at infinity. -/
theorem tendsto_cayleyTransform : Tendsto (cayleyTransform P) (Bornology.cobounded ℂ) (𝓝 P) := by
  have h1 : Tendsto (fun z : ℂ => z + I) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) :=
    tendsto_add_const_cobounded I
  have h2 : Tendsto (fun z : ℂ => P * (1 - 2 * I * (z + I)⁻¹)) (Bornology.cobounded ℂ)
      (𝓝 (P * (1 - 2 * I * 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub
      (tendsto_const_nhds.mul (tendsto_inv₀_cobounded.comp h1)))
  rw [mul_zero, sub_zero, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [h1.eventually (Bornology.eventually_ne_cobounded 0)] with z hz
  rw [cayleyTransform]
  field_simp
  ring

/-- The transform is the action of a matrix on the projective line `ℂ ∪ {∞}`: the matrix with rows
`(P, -i P)` and `(1, i)` takes `z` to its transform, the pole `-i` to infinity and infinity to
`P`. -/
theorem exists_smul_eq_cayleyTransform : ∃ g : GL (Fin 2) ℂ, (g : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(P : ℂ), -(I * P); 1, I] ∧
    (∀ z : ℂ, z ≠ -I → g • (z : OnePoint ℂ) = cayleyTransform P z) ∧
    g • ((-I : ℂ) : OnePoint ℂ) = OnePoint.infty ∧ g • (OnePoint.infty : OnePoint ℂ) = (P : ℂ) := by
  have hdet : (!![(P : ℂ), -(I * P); 1, I] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    rw [Matrix.det_fin_two_of]
    have : (P : ℂ) * I - -(I * P) * 1 = 2 * I * P := by ring
    rw [this]
    exact mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) P.coe_ne_zero
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero _ hdet, rfl, fun z hz => ?_, ?_, ?_⟩
  · have h0 : z + I ≠ 0 := fun e => hz (eq_neg_of_add_eq_zero_left e)
    rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, h0, cayleyTransform]
    ring
  · rw [OnePoint.smul_some_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]
  · rw [OnePoint.smul_infty_eq_ite]
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero]

end CayleyTransformSanity

end Published3
