/-
Tests for Viviani's curve.
-/
import Canon.Lemmas.Knot.StandardCurves
import Canon.Published3.Geometry.VivianiCurve
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Tests for `Published3.vivianiCurve`

* The curve is the whole intersection of the unit sphere with the cylinder of diameter `1` that
  touches the sphere and contains the axis of the sphere.
* It has the period `2π` and one double point, at which the cylinder touches the sphere.
* Its velocity at `t` has the length `√(1 + cos² t)`, so it has no singular points.
-/

namespace Published3

namespace VivianiCurveSanity

open Real

/-- **The intersection of the sphere and the cylinder**: the points of the curve are those of the
unit sphere at the distance `1 / 2` from the vertical line through `(1 / 2, 0, 0)`. -/
theorem range_vivianiCurve : Set.range vivianiCurve =
    {x | ‖x‖ = 1 ∧ (x 0 - 1 / 2) ^ 2 + x 1 ^ 2 = (1 / 2) ^ 2} := by
  have hn (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ = 1 ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    rw [EuclideanSpace.norm_eq, sqrt_eq_one, Fin.sum_univ_three]
    simp only [norm_eq_abs, sq_abs]
  ext x
  rw [Set.mem_ofPred_eq, hn]
  constructor
  · rintro ⟨t, rfl⟩
    have h := sin_sq_add_cos_sq t
    constructor
    · show (cos t ^ 2) ^ 2 + (cos t * sin t) ^ 2 + sin t ^ 2 = 1
      linear_combination (cos t ^ 2 + 1) * h
    · show (cos t ^ 2 - 1 / 2) ^ 2 + (cos t * sin t) ^ 2 = (1 / 2) ^ 2
      linear_combination cos t ^ 2 * h
  · rintro ⟨h1, h2⟩
    have h3 : x 2 ^ 2 = 1 - x 0 := by linear_combination h1 - h2
    have h4 : x 1 ^ 2 = x 0 * (1 - x 0) := by linear_combination h2
    have h0 : 0 ≤ x 0 := by nlinarith [sq_nonneg (x 1)]
    have h5 : x 2 ^ 2 ≤ 1 := by linarith
    have hs : sin (arcsin (x 2)) = x 2 :=
      sin_arcsin (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h5)).1
        (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h5)).2
    have hc : cos (arcsin (x 2)) ^ 2 = x 0 := by
      rw [cos_sq', hs, h3]; ring
    have h6 : (cos (arcsin (x 2)) * x 2) ^ 2 = x 1 ^ 2 := by
      rw [mul_pow, hc, h3, h4]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h6 with h | h
    · refine ⟨arcsin (x 2), ?_⟩
      ext i
      fin_cases i
      · exact hc
      · exact (congrArg _ hs).trans h
      · exact hs
    · refine ⟨π - arcsin (x 2), ?_⟩
      ext i
      fin_cases i
      · show cos (π - arcsin (x 2)) ^ 2 = x 0
        rw [cos_pi_sub, neg_sq, hc]
      · show cos (π - arcsin (x 2)) * sin (π - arcsin (x 2)) = x 1
        rw [cos_pi_sub, sin_pi_sub, hs, neg_mul, h, neg_neg]
      · show sin (π - arcsin (x 2)) = x 2
        rw [sin_pi_sub, hs]

/-- The curve closes up after `2π`. -/
theorem periodic_vivianiCurve : Function.Periodic vivianiCurve (2 * π) := fun t => by
  simp [vivianiCurve]

/-- **One double point**: two different points of the circle `ℝ / 2πℤ` have the same image only if
they are `0` and `π`, and both of these are sent to the point `(1, 0, 0)`. -/
theorem vivianiCurve_eq_vivianiCurve_iff (s t : ℝ) : vivianiCurve s = vivianiCurve t ↔
    (s : Angle) = t ∨ vivianiCurve s = !₂[1, 0, 0] ∧ vivianiCurve t = !₂[1, 0, 0] := by
  have key (r : ℝ) (h : sin r = 0) : vivianiCurve r = !₂[1, 0, 0] := by
    have h' : cos r ^ 2 = 1 := by rw [cos_sq', h]; norm_num
    simp [vivianiCurve, h, h']
  constructor
  · intro h
    have h1 : cos s * sin s = cos t * sin t := congrArg (· 1) h
    have h2 : sin s = sin t := congrArg (· 2) h
    by_cases h3 : sin t = 0
    · exact .inr ⟨key s (h2.trans h3), key t h3⟩
    · rw [h2] at h1
      exact .inl (Angle.cos_sin_inj (mul_right_cancel₀ h3 h1) h2)
  · rintro (h | ⟨h, h'⟩)
    · have hc : cos s = cos t := by rw [← Angle.cos_coe, h, Angle.cos_coe]
      have hs : sin s = sin t := by rw [← Angle.sin_coe, h, Angle.sin_coe]
      rw [vivianiCurve, hc, hs, vivianiCurve]
    · rw [h, h']

/-- The curve passes through the double point at `0` and at `π`. -/
theorem vivianiCurve_zero : vivianiCurve 0 = !₂[1, 0, 0] ∧ vivianiCurve π = !₂[1, 0, 0] := by
  constructor <;> simp [vivianiCurve]

/-- The curve passes through the poles of the sphere. -/
theorem vivianiCurve_pi_div_two :
    vivianiCurve (π / 2) = !₂[0, 0, 1] ∧ vivianiCurve (-(π / 2)) = !₂[0, 0, -1] := by
  constructor <;> simp [vivianiCurve]

/-- The velocity of the curve; its length is `√(1 + cos² t)`, which is never zero. -/
theorem hasDerivAt_vivianiCurve (t : ℝ) :
    HasDerivAt vivianiCurve !₂[-sin (2 * t), cos (2 * t), cos t] t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · refine ((hasDerivAt_cos t).pow 2).congr_deriv ?_
    show _ = -sin (2 * t)
    rw [sin_two_mul]
    ring
  · refine ((hasDerivAt_cos t).mul (hasDerivAt_sin t)).congr_deriv ?_
    show _ = cos (2 * t)
    rw [cos_two_mul']
    ring
  · exact hasDerivAt_sin t

theorem norm_deriv_vivianiCurve (t : ℝ) : ‖deriv vivianiCurve t‖ = √(1 + cos t ^ 2) := by
  rw [(hasDerivAt_vivianiCurve t).deriv, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  congr 1
  show ‖-sin (2 * t)‖ ^ 2 + ‖cos (2 * t)‖ ^ 2 + ‖cos t‖ ^ 2 = _
  rw [norm_neg, norm_eq_abs, norm_eq_abs, norm_eq_abs, sq_abs, sq_abs, sq_abs, sin_sq_add_cos_sq]

end VivianiCurveSanity

end Published3
