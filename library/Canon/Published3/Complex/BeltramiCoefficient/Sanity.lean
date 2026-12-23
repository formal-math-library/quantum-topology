/-
Tests for the Beltrami coefficient of a metric.
-/
import Canon.Published3.Complex.BeltramiCoefficient
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Tests for the Beltrami coefficient

* The coefficient `μ` of a positive definite form has absolute value less than one, and the form is
  a multiple of `|z + μ z̄|²`; it is the only such number.
* The metric `|df|²` of a map has the coefficient of the Beltrami equation of the map.
* The coefficient is zero exactly for the multiples of `x² + y²`.
* One value.
-/

namespace Published3.BeltramiCoefficientSanity

open Complex ComplexConjugate

/-- The absolute value of `z + μ z̄` in coordinates. -/
theorem norm_add_sq (μ z : ℂ) : ‖z + μ * conj z‖ ^ 2 =
    (1 + ‖μ‖ ^ 2 + 2 * μ.re) * z.re ^ 2 + 2 * (2 * μ.im) * z.re * z.im +
      (1 + ‖μ‖ ^ 2 - 2 * μ.re) * z.im ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im]
  ring

/-- The coefficient of a positive definite form has absolute value less than one, and the form is a
positive multiple of `|z + μ z̄|²`. -/
theorem norm_lt_one_and_form_eq {E F G : ℝ} (hE : 0 < E) (h : F ^ 2 < E * G) :
    ‖beltramiCoefficient E F G‖ < 1 ∧ ∃ c > 0, ∀ z : ℂ,
      E * z.re ^ 2 + 2 * F * z.re * z.im + G * z.im ^ 2 =
        c * ‖z + beltramiCoefficient E F G * conj z‖ ^ 2 := by
  have hG : 0 < G := (mul_pos_iff_of_pos_left hE).1 ((sq_nonneg F).trans_lt h)
  have hS : 0 < √(E * G - F ^ 2) := Real.sqrt_pos.2 (sub_pos.2 h)
  have hS2 : √(E * G - F ^ 2) ^ 2 = E * G - F ^ 2 := Real.sq_sqrt (sub_pos.2 h).le
  have hre : (beltramiCoefficient E F G).re = (E - G) / (E + G + 2 * √(E * G - F ^ 2)) := by
    rw [beltramiCoefficient, div_ofReal_re]
    simp
  have him : (beltramiCoefficient E F G).im = 2 * F / (E + G + 2 * √(E * G - F ^ 2)) := by
    rw [beltramiCoefficient, div_ofReal_im]
    simp
  set S := √(E * G - F ^ 2)
  have hD : 0 < E + G + 2 * S := by positivity
  have hn : ‖beltramiCoefficient E F G‖ ^ 2 = (E + G - 2 * S) / (E + G + 2 * S) := by
    rw [Complex.sq_norm, normSq_apply, hre, him]
    field_simp
    linear_combination 4 * hS2
  refine ⟨?_, (E + G + 2 * S) / 4, by positivity, fun z => ?_⟩
  · rw [← sq_lt_one_iff₀ (norm_nonneg _), hn, div_lt_one hD]
    linarith
  · rw [norm_add_sq, hn, hre, him]
    field_simp
    ring

/-- **Uniqueness**: if the form `E x² + 2 F x y + G y²` is a positive multiple of `|z + μ z̄|²` with
`|μ| < 1`, then `μ` is its Beltrami coefficient. -/
theorem eq_of_form {E F G c : ℝ} {μ : ℂ} (hc : 0 < c) (hμ : ‖μ‖ < 1)
    (h : ∀ z : ℂ, E * z.re ^ 2 + 2 * F * z.re * z.im + G * z.im ^ 2 = c * ‖z + μ * conj z‖ ^ 2) :
    μ = beltramiCoefficient E F G := by
  simp only [norm_add_sq] at h
  have hE := h 1
  have hG := h I
  have hF := h (1 + I)
  simp at hE hG hF
  have hF' : F = c * (2 * μ.im) := by linarith
  have hs : E * G - F ^ 2 = (c * (1 - ‖μ‖ ^ 2)) ^ 2 := by
    have := Complex.sq_norm μ
    rw [normSq_apply] at this
    rw [hE, hG, hF']
    linear_combination 4 * c ^ 2 * this
  have h1 : 0 ≤ c * (1 - ‖μ‖ ^ 2) := by
    have : ‖μ‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hμ.le
    exact mul_nonneg hc.le (by linarith)
  have h2 : E + G + 2 * √(E * G - F ^ 2) = 4 * c := by
    rw [hs, Real.sqrt_sq h1, hE, hG]
    ring
  have h3 : ((4 * c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [beltramiCoefficient, h2, eq_div_iff h3, hE, hG, hF']
  apply Complex.ext <;> simp <;> ring

/-- **The Beltrami equation**: the metric `|a dz + b dz̄|²` of an orientation preserving linear map
has the coefficient `b / a`. -/
theorem beltramiCoefficient_pullback {a b : ℂ} (h : ‖b‖ < ‖a‖) :
    beltramiCoefficient (‖a + b‖ ^ 2) (inner ℝ (a + b) (I * (a - b))) (‖I * (a - b)‖ ^ 2) =
      b / a := by
  have ha : 0 < ‖a‖ := (norm_nonneg b).trans_lt h
  have ha0 : a ≠ 0 := norm_pos_iff.1 ha
  refine (eq_of_form (c := ‖a‖ ^ 2) (by positivity) ?_ fun z => ?_).symm
  · rwa [norm_div, div_lt_one ha]
  · have h1 : ‖a‖ ^ 2 * ‖z + b / a * conj z‖ ^ 2 = ‖a * z + b * conj z‖ ^ 2 := by
      rw [← mul_pow, ← norm_mul]
      congr 2
      field_simp
    rw [h1, Complex.inner]
    simp only [Complex.sq_norm, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re, conj_im,
      sub_re, sub_im, I_re, I_im]
    ring

/-- The coefficient is zero exactly for the conformal metrics. -/
theorem beltramiCoefficient_eq_zero_iff {E F G : ℝ} (hE : 0 < E) (h : F ^ 2 < E * G) :
    beltramiCoefficient E F G = 0 ↔ E = G ∧ F = 0 := by
  refine ⟨fun h0 => ?_, fun ⟨h1, h2⟩ => by simp [beltramiCoefficient, h1, h2]⟩
  obtain ⟨-, c, -, hc⟩ := norm_lt_one_and_form_eq hE h
  simp only [h0, norm_add_sq] at hc
  have h1 := hc 1
  have h2 := hc I
  have h3 := hc (1 + I)
  simp at h1 h2 h3
  exact ⟨h1.trans h2.symm, by linarith⟩

/-- The value for `2 x² + 2 x y + y²`. -/
theorem beltramiCoefficient_two_one_one : beltramiCoefficient 2 1 1 = (1 + 2 * I) / 5 := by
  norm_num [beltramiCoefficient]

end Published3.BeltramiCoefficientSanity
