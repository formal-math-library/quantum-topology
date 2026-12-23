/-
Tests for the figure-eight curve.
-/
import Canon.Lemmas.Diagram.CurveFamilies
import Canon.Published3.Geometry.FigureEightCurve
import Canon.Published3.Geometry.GeronoLemniscate
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Tests for `Published3.figureEightCurve`

* The curve is the lemniscate of Gerono with its height doubled.
* It closes up after `2π`, and its one double point is the origin.
* Values along the right lobe.
-/

namespace Published3

namespace FigureEightCurveSanity

open Diagram Real

/-- **The equation of the curve**: it is the lemniscate of Gerono `x⁴ = x² - (y / 2)²` with the
height doubled. -/
theorem range_figureEightCurve :
    Set.range figureEightCurve = {x | x 0 ^ 4 = x 0 ^ 2 - (x 1 / 2) ^ 2} := by
  ext x
  rw [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, rfl⟩
    show sin t ^ 4 = sin t ^ 2 - (sin (2 * t) / 2) ^ 2
    rw [sin_two_mul]
    linear_combination sin t ^ 2 * sin_sq_add_cos_sq t
  · intro h
    have h1 : (x 1 / 2) ^ 2 = x 0 ^ 2 * (1 - x 0 ^ 2) := by linear_combination h
    have h2 : x 0 ^ 2 ≤ 1 := by
      by_contra! h2
      nlinarith [sq_nonneg (x 1 / 2)]
    have hs : sin (arcsin (x 0)) = x 0 :=
      sin_arcsin (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)).1
        (abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h2)).2
    have h3 : (x 0 * cos (arcsin (x 0))) ^ 2 = (x 1 / 2) ^ 2 := by
      rw [mul_pow, cos_sq', hs, h1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
    · refine ⟨arcsin (x 0), ?_⟩
      ext i
      fin_cases i
      · exact hs
      · show sin (2 * arcsin (x 0)) = x 1
        rw [sin_two_mul, hs]
        linarith
    · refine ⟨π - arcsin (x 0), ?_⟩
      ext i
      fin_cases i
      · exact (sin_pi_sub _).trans hs
      · show sin (2 * (π - arcsin (x 0))) = x 1
        rw [sin_two_mul, sin_pi_sub, cos_pi_sub, hs]
        linarith

/-- The curve closes up after `2π`. -/
theorem periodic_figureEightCurve : Function.Periodic figureEightCurve (2 * π) := fun t => by
  simp only [figureEightCurve, sin_two_mul, sin_add_two_pi, cos_add_two_pi]

/-- **One double point**: two different points of the circle `ℝ / 2πℤ` have the same image only at
the origin. -/
theorem figureEightCurve_eq_figureEightCurve_iff (s t : ℝ) :
    figureEightCurve s = figureEightCurve t ↔
      (s : Angle) = t ∨ figureEightCurve s = 0 ∧ figureEightCurve t = 0 := by
  have key (r : ℝ) (h : sin r = 0) : figureEightCurve r = 0 := by
    ext i
    fin_cases i <;> simp [figureEightCurve, sin_two_mul, h]
  constructor
  · intro h
    have h0 : sin s = sin t := congrArg (· 0) h
    have h1 : sin (2 * s) = sin (2 * t) := congrArg (· 1) h
    by_cases h3 : sin t = 0
    · exact .inr ⟨key s (h0.trans h3), key t h3⟩
    · rw [sin_two_mul, sin_two_mul, h0] at h1
      exact .inl (Angle.cos_sin_inj (mul_left_cancel₀ (mul_ne_zero two_ne_zero h3) h1) h0)
  · rintro (h | ⟨h, h'⟩)
    · have hc : cos s = cos t := by rw [← Angle.cos_coe, h, Angle.cos_coe]
      have hs : sin s = sin t := by rw [← Angle.sin_coe, h, Angle.sin_coe]
      rw [figureEightCurve, figureEightCurve, sin_two_mul, sin_two_mul, hc, hs]
    · rw [h, h']

/-- The curve passes through the origin at `0` and at `π`, and between these two parameters it runs
around the right lobe, through the points `(√2 / 2, 1)`, `(1, 0)` and `(√2 / 2, -1)`. -/
theorem figureEightCurve_values : figureEightCurve 0 = 0 ∧ figureEightCurve (π / 4) = !₂[√2 / 2, 1] ∧
    figureEightCurve (π / 2) = !₂[1, 0] ∧ figureEightCurve (3 * π / 4) = !₂[√2 / 2, -1] ∧
      figureEightCurve π = 0 := by
  have h3 : sin (3 * π / 4) = √2 / 2 := by
    rw [show 3 * π / 4 = π - π / 4 by ring, sin_pi_sub, sin_pi_div_four]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i
  · exact sin_zero
  · exact (congrArg sin (mul_zero 2)).trans sin_zero
  · exact sin_pi_div_four
  · exact (congrArg sin (by ring)).trans sin_pi_div_two
  · exact sin_pi_div_two
  · exact (congrArg sin (by ring)).trans sin_pi
  · exact h3
  · show sin (2 * (3 * π / 4)) = -1
    rw [show 2 * (3 * π / 4) = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  · exact sin_pi
  · exact sin_two_pi

/-- It is the figure eight `t ↦ (cos t, sin 2t)` with another starting point and direction. -/
theorem figureEightCurve_eq_eight (t : ℝ) : figureEightCurve t = PlaneCurve.eight (π / 2 - t) := by
  ext i
  fin_cases i
  · exact (cos_pi_div_two_sub t).symm
  · show sin (2 * t) = sin (2 * (π / 2 - t))
    rw [mul_sub, mul_div_cancel₀ π two_ne_zero, sin_pi_sub]

/-- Run through in the time one and drawn in the complex plane, it is the lemniscate of Gerono with
half width and half height `1`. -/
theorem geronoLemniscate_eq (t : ℝ) : geronoLemniscate 0 1 1 t =
    ⟨figureEightCurve (2 * π * t) 0, figureEightCurve (2 * π * t) 1⟩ := by
  rw [geronoLemniscate, zero_add, one_mul, one_mul, show 4 * π * t = 2 * (2 * π * t) by ring]
  rfl

end FigureEightCurveSanity

end Published3
