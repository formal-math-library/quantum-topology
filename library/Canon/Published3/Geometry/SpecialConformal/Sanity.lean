/-
Tests for the special conformal transformations.
-/
import Canon.Published3.Geometry.SpecialConformal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Tests for `Published3.specialConformal`

The transformation is the translation by `-b` between two inversions, the transformations with
parameters `b` and `c` compose to that with parameter `b + c`, and distances change by the
denominators.  In the plane the transformation is `z ↦ z / (1 - b̄ z)`.
-/

namespace Published3.SpecialConformalSanity

open EuclideanGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Value. With the parameter `0` the denominator is `1` and the transformation is the identity. -/
theorem specialConformal_zero_left (x : E) :
    specialConformalDenominator 0 x = 1 ∧ specialConformal 0 x = x := by
  have h : specialConformalDenominator 0 x = 1 := by simp [specialConformalDenominator]
  exact ⟨h, by simp [specialConformal, h]⟩

/-- Value. On the real line the transformation is `x ↦ x / (1 - b x)`: with `b = 1/4` the
denominator at `2` is `1/4`, and `2` goes to `4`. -/
theorem specialConformal_real :
    specialConformalDenominator (1 / 4 : ℝ) 2 = 1 / 4 ∧ specialConformal (1 / 4 : ℝ) 2 = 4 := by
  norm_num [specialConformal, specialConformalDenominator]

/-- Value. The origin is fixed. -/
theorem specialConformal_zero_right (b : E) : specialConformal b 0 = 0 := by
  simp [specialConformal]

/-- Property. Away from the origin the denominator is `|x|²` times the squared distance of `b` from
the inverse point of `x`. -/
theorem specialConformalDenominator_eq (b : E) {x : E} (hx : x ≠ 0) :
    specialConformalDenominator b x = ‖x‖ ^ 2 * dist (inversion 0 1 x) b ^ 2 := by
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h : inversion 0 1 x - b = (‖x‖ ^ 2)⁻¹ • x - b := by simp [inversion]
  rw [dist_eq_norm, h, @norm_sub_sq_real, norm_smul, real_inner_smul_left, real_inner_comm,
    specialConformalDenominator]
  simp only [norm_inv, norm_pow, norm_norm]
  field_simp

/-- Property. Away from the origin the denominator vanishes only at the inverse point of `b`. -/
theorem specialConformalDenominator_eq_zero_iff {b x : E} (hx : x ≠ 0) :
    specialConformalDenominator b x = 0 ↔ inversion 0 1 x = b := by
  rw [specialConformalDenominator_eq b hx]
  simp [hx]

/-- Property of the source. The special conformal transformation is an inversion, followed by the
translation by `-b` and by the inversion again. -/
theorem specialConformal_eq_inversion (b : E) {x : E} (hx : x ≠ 0) :
    specialConformal b x = inversion 0 1 (inversion 0 1 x - b) := by
  have hx' : ‖x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hx)
  have hd : specialConformalDenominator b x = ‖x‖ ^ 2 * ‖inversion 0 1 x - b‖ ^ 2 := by
    rw [specialConformalDenominator_eq b hx, dist_eq_norm]
  have hi : x - ‖x‖ ^ 2 • b = ‖x‖ ^ 2 • (inversion 0 1 x - b) := by
    simp [inversion, smul_sub, smul_smul, hx']
  rw [specialConformal, hi, hd, smul_smul]
  generalize inversion 0 1 x - b = y
  simp [inversion, mul_inv_rev, hx']

/-- The squared norm of the image of a point is that of the point divided by the denominator. -/
theorem norm_specialConformal_sq {b x : E} (h : specialConformalDenominator b x ≠ 0) :
    ‖specialConformal b x‖ ^ 2 = ‖x‖ ^ 2 / specialConformalDenominator b x := by
  rw [specialConformal, norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs,
    @norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm, eq_div_iff h]
  rw [inv_mul_eq_div, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 2 h), norm_pow, norm_norm]
  have e : specialConformalDenominator b x = 1 - 2 * inner ℝ b x + ‖b‖ ^ 2 * ‖x‖ ^ 2 := rfl
  linear_combination (-‖x‖ ^ 2 * specialConformalDenominator b x) * e

/-- Property. Distances change by the denominators: `|S x - S y|² D(x) D(y) = |x - y|²`.  So near
`x` the transformation `S` divides lengths by `D(x)`. -/
theorem dist_specialConformal {b x y : E} (hx : specialConformalDenominator b x ≠ 0)
    (hy : specialConformalDenominator b y ≠ 0) :
    dist (specialConformal b x) (specialConformal b y) ^ 2 *
      (specialConformalDenominator b x * specialConformalDenominator b y) = dist x y ^ 2 := by
  rw [dist_eq_norm, dist_eq_norm, @norm_sub_sq_real, norm_specialConformal_sq hx,
    norm_specialConformal_sq hy, @norm_sub_sq_real]
  simp only [specialConformal, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
    inner_sub_right, real_inner_self_eq_norm_sq]
  field_simp
  simp only [specialConformalDenominator, real_inner_comm b]
  ring

/-- Property. The denominators of two transformations in turn multiply. -/
theorem specialConformalDenominator_add {b x : E} (c : E)
    (h : specialConformalDenominator b x ≠ 0) :
    specialConformalDenominator b x * specialConformalDenominator c (specialConformal b x) =
      specialConformalDenominator (b + c) x := by
  rw [specialConformalDenominator.eq_def c, norm_specialConformal_sq h, specialConformal,
    real_inner_smul_right, inner_sub_right, real_inner_smul_right]
  field_simp
  rw [specialConformalDenominator, specialConformalDenominator, @norm_add_sq_real, inner_add_left,
    real_inner_comm b c]
  ring

/-- Property. The transformations with parameters `b` and `c` compose to that with parameter
`b + c`. -/
theorem specialConformal_specialConformal {b x : E} (c : E)
    (h : specialConformalDenominator b x ≠ 0) :
    specialConformal c (specialConformal b x) = specialConformal (b + c) x := by
  have hs : specialConformalDenominator b x •
      (specialConformal b x - ‖specialConformal b x‖ ^ 2 • c) = x - ‖x‖ ^ 2 • (b + c) := by
    rw [norm_specialConformal_sq h, smul_sub, smul_smul, mul_div_cancel₀ _ h, specialConformal,
      smul_inv_smul₀ h, smul_add, sub_add_eq_sub_sub]
  rw [specialConformal, specialConformal.eq_def (b + c), ← hs,
    ← specialConformalDenominator_add c h, mul_inv_rev, smul_smul, inv_mul_cancel_right₀ h]

/-- Value. In the plane of complex numbers the transformation is the Möbius transformation
`z ↦ z / (1 - b̄ z)`. -/
theorem specialConformal_complex (b z : ℂ) :
    specialConformal b z = z / (1 - (starRingEnd ℂ) b * z) := by
  have hd : (specialConformalDenominator b z : ℂ) =
      (1 - (starRingEnd ℂ) b * z) * (1 - b * (starRingEnd ℂ) z) := by
    rw [specialConformalDenominator, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.inner]
    apply Complex.ext <;> simp [Complex.normSq_apply] <;> ring
  have hn : z - (‖z‖ ^ 2 : ℝ) • b = z * (1 - b * (starRingEnd ℂ) z) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.real_smul, ← Complex.mul_conj]
    ring
  rw [specialConformal, hn, Complex.real_smul, Complex.ofReal_inv, hd]
  by_cases h : 1 - b * (starRingEnd ℂ) z = 0
  · have h' : 1 - (starRingEnd ℂ) b * z = 0 := by
      simpa using congrArg (starRingEnd ℂ) h
    simp [h, h']
  · field_simp

/-- Value. Along the first axis, with the parameter `-u e₀`, the denominator is
`1 + 2 u x₀ + u² |x|²`. -/
theorem specialConformalDenominator_single {n : ℕ} (u : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    specialConformalDenominator (EuclideanSpace.single 0 (-u)) x =
      1 + 2 * u * x 0 + u ^ 2 * ∑ i, x i ^ 2 := by
  simp [specialConformalDenominator, EuclideanSpace.inner_single_left,
    EuclideanSpace.real_norm_sq_eq]
  ring

end Published3.SpecialConformalSanity
