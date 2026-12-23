import Canon.Published3.Complex.BlaschkeFactor
import Mathlib.Analysis.Complex.CanonicalDecomposition

/-!
# Tests for `Published3.blaschkeFactor`

* Values: `a` goes to `0` and `0` to `-a`; the factor of `0` is the identity; for `a = i / 2` the
  point `-i / 2` goes to `-4 i / 5`.
* Properties: for `|a| < 1` the open unit disc is mapped bijectively onto itself, and so is the unit
  circle; the inverse is the factor of `-a`; the factor is holomorphic on the disc, with derivative
  `1 - |a|²` at `0` and `1 / (1 - |a|²)` at `a`. It is the inverse of the canonical factor of
  Mathlib for the unit disc.
* Non-example: for `|a| > 1` the centre of the disc goes outside of the disc.
-/

namespace Published3

namespace BlaschkeFactorSanity

open Complex Set Metric
open scoped ComplexConjugate

/-- Value. The point `a` goes to the centre of the disc. -/
theorem blaschkeFactor_self (a : ℂ) : blaschkeFactor a a = 0 := by
  simp [blaschkeFactor]

/-- Value. The centre of the disc goes to `-a`. -/
theorem blaschkeFactor_apply_zero (a : ℂ) : blaschkeFactor a 0 = -a := by
  simp [blaschkeFactor]

/-- Value. The Blaschke factor of `0` is the identity. -/
theorem blaschkeFactor_zero (z : ℂ) : blaschkeFactor 0 z = z := by
  simp [blaschkeFactor]

/-- Value. The Blaschke factor of `i / 2` takes `-i / 2` to `-4 i / 5`. -/
theorem blaschkeFactor_I_div_two : blaschkeFactor (I / 2) (-I / 2) = -(4 / 5) * I := by
  have h : conj (I / 2) * (-I / 2) = -1 / 4 := by
    simp only [map_div₀, conj_I, map_ofNat]
    linear_combination (1 / 4) * I_mul_I
  rw [blaschkeFactor, h]
  ring

/-- The difference of the squared norms of the denominator and the numerator. -/
private theorem sq_norm_sub (a z : ℂ) :
    ‖1 - conj a * z‖ ^ 2 - ‖z - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [← normSq_eq_norm_sq, normSq_apply, sub_re, sub_im, one_re, one_im, mul_re, mul_im,
    conj_re, conj_im]
  ring

/-- The denominator does not vanish on the closed disc. -/
private theorem denom_ne_zero {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  nlinarith [norm_nonneg a, norm_nonneg z]

/-- The norm of the value, compared with one. -/
private theorem one_sub_sq_norm {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    1 - ‖blaschkeFactor a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 := by
  have h1 : ‖1 - conj a * z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 h)
  rw [← sq_norm_sub, blaschkeFactor, norm_div, div_pow, sub_div, div_self h1]

/-- Property. For `|a| < 1` the inverse of the Blaschke factor of `a`, on the closed unit disc, is
the Blaschke factor of `-a`. -/
theorem blaschkeFactor_neg_blaschkeFactor {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    blaschkeFactor (-a) (blaschkeFactor a z) = z := by
  have h := denom_ne_zero ha hz
  have h1 : 1 - conj a * a ≠ 0 := denom_ne_zero ha ha.le
  have e1 : (z - a) / (1 - conj a * z) - -a = z * (1 - conj a * a) / (1 - conj a * z) := by
    rw [eq_div_iff h, sub_neg_eq_add, add_mul, div_mul_cancel₀ _ h]
    ring
  have e2 : 1 - conj (-a) * ((z - a) / (1 - conj a * z))
      = (1 - conj a * a) / (1 - conj a * z) := by
    rw [map_neg, eq_div_iff h, sub_mul, mul_assoc, div_mul_cancel₀ _ h]
    ring
  rw [blaschkeFactor, blaschkeFactor, e1, e2, div_div_div_cancel_right₀ h,
    mul_div_cancel_right₀ _ h1]

/-- Property. For `|a| < 1` the open unit disc is mapped bijectively onto itself. -/
theorem bijOn_ball {a : ℂ} (ha : ‖a‖ < 1) :
    BijOn (blaschkeFactor a) (ball 0 1) (ball 0 1) := by
  have key : ∀ {b : ℂ}, ‖b‖ < 1 → MapsTo (blaschkeFactor b) (ball 0 1) (ball 0 1) := by
    intro b hb z hz
    rw [mem_ball_zero_iff] at hz ⊢
    have h := denom_ne_zero hb hz.le
    have h1 : 0 < 1 - ‖blaschkeFactor b z‖ ^ 2 := by
      rw [one_sub_sq_norm h]
      have h2 : 0 < ‖1 - conj b * z‖ := norm_pos_iff.2 h
      have h3 : 0 < 1 - ‖b‖ ^ 2 := by nlinarith [norm_nonneg b]
      have h4 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      positivity
    nlinarith [norm_nonneg (blaschkeFactor b z)]
  have ha' : ‖-a‖ < 1 := by rwa [norm_neg]
  refine InvOn.bijOn (f' := blaschkeFactor (-a)) ⟨fun z hz => ?_, fun z hz => ?_⟩ (key ha) (key ha')
  · exact blaschkeFactor_neg_blaschkeFactor ha (mem_ball_zero_iff.1 hz).le
  · have := blaschkeFactor_neg_blaschkeFactor ha' (mem_ball_zero_iff.1 hz).le
    rwa [neg_neg] at this

/-- Property. For `|a| < 1` the points of the unit circle go to points of the unit circle. -/
theorem norm_blaschkeFactor_of_norm_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖blaschkeFactor a z‖ = 1 := by
  have h := one_sub_sq_norm (denom_ne_zero ha hz.le)
  rw [hz] at h
  norm_num at h
  nlinarith [norm_nonneg (blaschkeFactor a z)]

/-- Property. For `|a| < 1` the only zero in the closed unit disc is `a`. -/
theorem blaschkeFactor_eq_zero_iff {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    blaschkeFactor a z = 0 ↔ z = a := by
  rw [blaschkeFactor, div_eq_zero_iff, or_iff_left (denom_ne_zero ha hz), sub_eq_zero]

/-- The derivative of the factor away from the pole. -/
private theorem hasDerivAt_blaschkeFactor {a z : ℂ} (h : 1 - conj a * z ≠ 0) :
    HasDerivAt (blaschkeFactor a) ((1 - conj a * a) / (1 - conj a * z) ^ 2) z := by
  have h1 : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun w : ℂ => 1 - conj a * w) (-(conj a * 1)) z :=
    ((hasDerivAt_id z).const_mul (conj a)).const_sub 1
  refine (h1.div h2 h).congr_deriv ?_
  congr 1
  ring

/-- Property. For `|a| < 1` the factor is holomorphic on the open unit disc. -/
theorem differentiableOn_blaschkeFactor {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (blaschkeFactor a) (ball 0 1) := fun _ hz =>
  (hasDerivAt_blaschkeFactor
    (denom_ne_zero ha (mem_ball_zero_iff.1 hz).le)).differentiableAt.differentiableWithinAt

/-- Value. The derivative at the centre is `1 - |a|²`. -/
theorem deriv_blaschkeFactor_zero (a : ℂ) : deriv (blaschkeFactor a) 0 = 1 - ‖a‖ ^ 2 := by
  rw [(hasDerivAt_blaschkeFactor (by simp)).deriv, conj_mul']
  simp

/-- Value. For `|a| < 1` the derivative at the zero is `1 / (1 - |a|²)`. -/
theorem deriv_blaschkeFactor_self {a : ℂ} (ha : ‖a‖ < 1) :
    deriv (blaschkeFactor a) a = 1 / (1 - ‖a‖ ^ 2) := by
  have h := denom_ne_zero ha ha.le
  rw [(hasDerivAt_blaschkeFactor h).deriv, ← conj_mul']
  field_simp

/-- Property. The Blaschke factor is the inverse of the canonical factor of Mathlib for the unit
disc, which has its pole at `a`. -/
theorem blaschkeFactor_eq_inv_canonicalFactor (a z : ℂ) :
    blaschkeFactor a z = (canonicalFactor 1 a z)⁻¹ := by
  rw [blaschkeFactor, canonicalFactor_apply, inv_div]
  simp

/-- Non-example. For `|a| > 1` the centre of the disc goes to a point outside of the disc, so the
disc is not mapped onto itself. -/
theorem not_mapsTo_ball {a : ℂ} (ha : 1 < ‖a‖) :
    ¬ MapsTo (blaschkeFactor a) (ball 0 1) (ball 0 1) := by
  intro h
  have h1 := mem_ball_zero_iff.1 (h (mem_ball_self one_pos))
  rw [blaschkeFactor_apply_zero, norm_neg] at h1
  exact lt_asymm ha h1

end BlaschkeFactorSanity

end Published3
