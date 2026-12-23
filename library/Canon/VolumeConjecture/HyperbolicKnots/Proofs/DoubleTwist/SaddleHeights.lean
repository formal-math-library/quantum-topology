import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.SimplexSaddle

/-!
# The heights of the saddle of a double twist knot

In the colours `u` and `v` of its two bands the saddle of the double twist knot `J(k, l)` satisfies
`sin (k π u) cos (π u) = i sin (π u) cos (π v)` and `sin (l π v) cos (π v) = i sin (π v) cos (π u)`.
The left-hand sides grow with the imaginary parts of the colours, so these are small.

## Main results

* `KashaevVolumeConjecture.DoubleTwist.IsCritical.sin_mul_cos`: the two equations.
* `KashaevVolumeConjecture.DoubleTwist.IsCritical.sum_sq_im_corner_le`: the imaginary parts of the
  corners of the saddle.
-/

noncomputable section

open Complex Set KashaevVolumeConjecture.TwistKnots
open WRT.FigureEightAsymptotics (lobDeriv lobDeriv_eq re_two_mul_sin_pos)
open scoped Real

namespace KashaevVolumeConjecture.DoubleTwist

/-- The hyperbolic functions of the derivative of the inner rate. -/
theorem cosh_innerSlope_mul {z : ℂ} (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    cosh (innerSlope z) * cos (π * z) = 1 ∧ sinh (innerSlope z) * cos (π * z) = -sin (π * z) := by
  obtain ⟨h0, h1⟩ := exp_innerSlope_mul hz
  have h2 : cexp (-innerSlope z) * cos (π * z) = 1 + sin (π * z) := by
    rw [← h1, ← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  have h3 : cexp (innerSlope z) * cos (π * z) = 1 - sin (π * z) := by
    refine mul_right_cancel₀ h0 ?_
    linear_combination cos (π * z) * h1 + sin_sq_add_cos_sq (π * z)
  constructor
  · rw [cosh]
    linear_combination (h2 + h3) / 2
  · rw [sinh]
    linear_combination (h3 - h2) / 2

section Colours

variable {k l : ℝ} {w₁ w₂ u v : ℂ}

/-- **The equations of the saddle** in the colours of the two bands. -/
theorem IsCritical.sin_mul_cos (h : IsCritical k l 1 1 w₁ w₂) (hu : u = (w₁ + w₂) / 2)
    (hv : v = (innerSlope w₂ - innerSlope w₁) / (2 * π * I)) :
    sin (k * (π * u)) * cos (π * u) = I * sin (π * u) * cos (π * v) ∧
      sin (l * (π * v)) * cos (π * v) = I * sin (π * v) * cos (π * u) := by
  have a1 := h.re_mem_fst
  have a2 := h.re_mem_snd
  have ha := h.add_eq
  have hs := h.sub_eq
  rw [eq_div_iff two_pi_I_ne_zero] at hv
  rw [eq_div_iff two_ne_zero] at hu
  rw [ofReal_one] at ha hs
  have hq : w₁ - w₂ = 2 * (1 - l * v) := by
    refine mul_left_cancel₀ (div_ne_zero two_pi_I_ne_zero two_ne_zero) ?_
    linear_combination hs + l * hv
  have e1 : innerSlope w₁ = (π - (k * (π * u) + π * v)) * I := by
    linear_combination ha / 2 + hv / 2 + π * I * k / 2 * hu
  have e2 : innerSlope w₂ = (π - (k * (π * u) - π * v)) * I := by
    linear_combination ha / 2 - hv / 2 + π * I * k / 2 * hu
  obtain ⟨b1, b2⟩ := cosh_innerSlope_mul a1
  obtain ⟨b3, b4⟩ := cosh_innerSlope_mul a2
  have c1 : cos (π * u) ≠ 0 := cos_ne_zero_of_abs_re_lt (by
    have := congrArg re hu
    simp only [add_re, mul_re, re_ofNat, im_ofNat, mul_zero, sub_zero] at this
    exact abs_lt.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩)
  have c2 : cos (π * (1 - l * v)) ≠ 0 := cos_ne_zero_of_abs_re_lt (by
    have := congrArg re hq
    rw [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at this
    exact abs_lt.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩)
  rw [e1, cosh_mul_I, cos_pi_sub, cos_add] at b1
  rw [e1, sinh_mul_I, sin_pi_sub, sin_add] at b2
  rw [e2, cosh_mul_I, cos_pi_sub, cos_sub] at b3
  rw [e2, sinh_mul_I, sin_pi_sub, sin_sub] at b4
  have d1 : π * w₁ = π * u + π * (1 - l * v) := by linear_combination π / 2 * (hq - hu)
  have d2 : π * w₂ = π * u - π * (1 - l * v) := by linear_combination -π / 2 * (hu + hq)
  have d3 : sin (l * (π * v)) = sin (π * (1 - l * v)) := by
    rw [show π * (1 - l * v) = π - l * (π * v) by ring, sin_pi_sub]
  rw [d1, cos_add] at b1 b2
  rw [sin_add] at b2
  rw [d2, cos_sub] at b3 b4
  rw [sin_sub] at b4
  rw [d3]
  have s1 := sin_sq_add_cos_sq (π * (1 - l * v))
  have s2 := sin_sq_add_cos_sq (k * (π * u))
  have s3 := sin_sq_add_cos_sq (π * v)
  generalize cos (π * (1 - l * v)) = cQ at *
  generalize sin (π * (1 - l * v)) = sQ at *
  generalize cos (π * u) = cU at *
  generalize sin (π * u) = sU at *
  generalize cos (π * v) = cV at *
  generalize sin (π * v) = sV at *
  generalize cos (k * (π * u)) = cK at *
  generalize sin (k * (π * u)) = sK at *
  clear * - b1 b2 b3 b4 c1 c2 s1 s2 s3
  obtain ⟨m, hm⟩ : ∃ m, m = (cU * cQ - sU * sQ) * (cU * cQ + sU * sQ) := ⟨_, rfl⟩
  have f0 : m * (cK ^ 2 - sV ^ 2) = 1 := by
    linear_combination (cK ^ 2 - sV ^ 2) * hm - (cK * cV + sK * sV) * (cU * cQ + sU * sQ) * b1 +
      b3 + (cU * cQ - sU * sQ) * (cU * cQ + sU * sQ) * (sV ^ 2 * s2 - cK ^ 2 * s3)
  have f1 : cU * cQ = -(cK * cV) * m := by
    linear_combination -(cU * cQ + sU * sQ) / 2 * b1 - (cU * cQ - sU * sQ) / 2 * b3 + cK * cV * hm
  have f2 : sU * cQ = I * sK * cK * m := by
    linear_combination (b2 + b4) / 2 + (sK * cV + cK * sV) * I / 2 * (cU * cQ - sU * sQ) * b3 +
      (sK * cV - cK * sV) * I / 2 * (cU * cQ + sU * sQ) * b1 + I * sK * cK * m * s3 -
      I * sK * cK * (cV ^ 2 + sV ^ 2) * hm
  have f3 : cU * sQ = I * sV * cV * m := by
    linear_combination (b2 - b4) / 2 + (sK * cV + cK * sV) * I / 2 * (cU * cQ - sU * sQ) * b3 -
      (sK * cV - cK * sV) * I / 2 * (cU * cQ + sU * sQ) * b1 + I * sV * cV * m * s2 -
      I * sV * cV * (cK ^ 2 + sK ^ 2) * hm
  have f4 : cU ^ 2 = cV ^ 2 * m := by
    linear_combination (cU * cQ - cK * cV * m) * f1 + (cU * sQ + I * sV * cV * m) * f3 -
      cU ^ 2 * s1 + cV ^ 2 * m * f0 + sV ^ 2 * cV ^ 2 * m ^ 2 * I_sq
  constructor
  · refine mul_left_cancel₀ c2 ?_
    linear_combination sK * f1 - I * cV * f2 - sK * cK * cV * m * I_sq
  · refine mul_left_cancel₀ c1 ?_
    linear_combination cV * f3 - I * sV * f4

end Colours

section Corners

variable {z₁ z₂ u v s : ℂ} (h₁ : z₁.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
  (h₂ : z₂.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (hu : u = (z₁ + z₂) / 2)
  (hv : v = (innerSlope z₂ - innerSlope z₁) / (2 * π * I)) (hs : s = thirdColour z₁ z₂)
include h₁ h₂ hu hv hs

/-- The third colour in terms of the other two. -/
theorem sin_thirdColour : sin (π * s) = sin (π * u) * sin (π * v) := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := tetrahedronAngle_eq h₁ h₂ hu hv hs
  have h := (lobDeriv_add h₁ h₂ rfl rfl rfl rfl).2.2
  have hlob {a b : ℂ} (ha : a.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
      (hb : b.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) : ∃ L, lobDeriv (π * tetrahedronAngle a b) = -2 * L ∧
        cexp L = 2 * sin (π * tetrahedronAngle a b) := by
    have hm := re_tetrahedronAngle_mem ha hb
    have h0 : 0 < (π * tetrahedronAngle a b).re := by
      rw [re_ofReal_mul]
      exact mul_pos Real.pi_pos hm.1
    have h1 : (π * tetrahedronAngle a b).re < π := by
      rw [re_ofReal_mul]
      exact mul_lt_of_lt_one_right Real.pi_pos hm.2
    refine ⟨_, lobDeriv_eq h0 h1, exp_log fun h => ?_⟩
    have := re_two_mul_sin_pos h0 h1
    simp [h] at this
  obtain ⟨L₁, l₁, m₁⟩ := hlob h₁ h₂
  obtain ⟨L₂, l₂, m₂⟩ := hlob h₂ h₁
  obtain ⟨L₃, l₃, m₃⟩ := hlob (neg_re_mem h₂) (neg_re_mem h₁)
  obtain ⟨L₄, l₄, m₄⟩ := hlob (neg_re_mem h₁) (neg_re_mem h₂)
  rw [l₁, l₂, l₃, l₄] at h
  have h3 : cexp L₁ * cexp L₄ = cexp L₂ * cexp L₃ := by
    rw [← exp_add, ← exp_add]
    congr 1
    linear_combination -h / 2
  have t (x y : ℂ) : 2 * sin x * (2 * sin y) = 2 * (cos (x - y) - cos (x + y)) := by
    rw [cos_sub, cos_add]
    ring
  rw [m₁, m₂, m₃, m₄, t, t, e₁, e₂, e₃, e₄,
    show π * (1 / 4 + (u + v + s) / 2) - π * (1 / 4 + (-u - v + s) / 2) = π * u + π * v by ring,
    show π * (1 / 4 + (u + v + s) / 2) + π * (1 / 4 + (-u - v + s) / 2) = π * s + π / 2 by ring,
    show π * (1 / 4 + (u - v - s) / 2) - π * (1 / 4 + (-u + v - s) / 2) = π * u - π * v by ring,
    show π * (1 / 4 + (u - v - s) / 2) + π * (1 / 4 + (-u + v - s) / 2) = π / 2 - π * s by ring,
    cos_add_pi_div_two, cos_pi_div_two_sub, cos_add, cos_sub] at h3
  linear_combination h3 / 4

/-- The imaginary parts of the corners in terms of the colours. -/
theorem sum_sq_im_corner : ∑ i, (corner (simplexPoint z₁ z₂) i).im ^ 2 =
    u.im ^ 2 + v.im ^ 2 + s.im ^ 2 := by
  obtain ⟨e₁, e₂, e₃, e₄⟩ := tetrahedronAngle_eq h₁ h₂ hu hv hs
  rw [corner_simplexPoint h₁ h₂, e₁, e₂, e₃, e₄]
  simp only [Fin.sum_univ_four, Matrix.cons_val, add_im, sub_im, neg_im, div_ofNat_im, one_im]
  ring

end Corners

section Band

variable {k : ℝ} {a b s : ℂ}

/-- The modulus of the sine. -/
theorem norm_sin_sq (z : ℂ) : ‖sin z‖ ^ 2 = 1 - Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h : sin z =
      (Real.sin z.re * Real.cosh z.im : ℝ) + (Real.cos z.re * Real.sinh z.im : ℝ) * I := by
    push_cast
    exact sin_eq z
  rw [h, ← normSq_eq_norm_sq, normSq_add_mul_I]
  linear_combination Real.sin z.re ^ 2 * Real.cosh_sq z.im +
    (1 + Real.sinh z.im ^ 2) * Real.sin_sq_add_cos_sq z.re

/-- The modulus of the cosine. -/
theorem norm_cos_sq (z : ℂ) : ‖cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have h : cos z =
      (Real.cos z.re * Real.cosh z.im : ℝ) + (-(Real.sin z.re * Real.sinh z.im) : ℝ) * I := by
    push_cast
    rw [cos_eq z]
    ring
  rw [h, ← normSq_eq_norm_sq, normSq_add_mul_I]
  linear_combination Real.cos z.re ^ 2 * Real.cosh_sq z.im +
    Real.sinh z.im ^ 2 * Real.sin_sq_add_cos_sq z.re

/-- The modulus of the equation of a band. -/
theorem sinh_sq_mul_le (h : sin (k * a) * cos a = I * sin a * cos b) :
    Real.sinh (k * a.im) ^ 2 * (Real.cos a.re ^ 2 + Real.sinh a.im ^ 2) ≤
      (1 - Real.cos a.re ^ 2 + Real.sinh a.im ^ 2) * (Real.cos b.re ^ 2 + Real.sinh b.im ^ 2) := by
  have h1 := congrArg (fun z => ‖z‖ ^ 2) h
  simp only [norm_mul, norm_I, one_mul, mul_pow, norm_sin_sq, norm_cos_sq, re_ofReal_mul,
    im_ofReal_mul] at h1
  rw [← h1]
  gcongr
  linarith [Real.cos_sq_le_one (k * a.re)]

/-- The real part of the equation of a band, multiplied by the conjugate of the cosine. -/
theorem sin_mul_cosh_eq (h : sin (k * a) * cos a = I * sin a * cos b) :
    Real.sin (k * a.re) * Real.cosh (k * a.im) * (Real.cos a.re ^ 2 + Real.sinh a.im ^ 2) =
      Real.sin a.re * Real.cos a.re * Real.sin b.re * Real.sinh b.im -
        Real.sinh a.im * Real.cosh a.im * Real.cos b.re * Real.cosh b.im := by
  rw [sin_eq (k * a), cos_eq a, sin_eq a, cos_eq b, re_ofReal_mul, im_ofReal_mul] at h
  have h1 := congrArg re h
  have h2 := congrArg im h
  simp only [← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh, mul_re, mul_im, add_re,
    add_im, sub_re, sub_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_mul, one_mul,
    add_zero, zero_add, sub_zero, zero_sub] at h1 h2
  linear_combination Real.cos a.re * Real.cosh a.im * h1 - Real.sin a.re * Real.sinh a.im * h2 +
    (Real.cos a.re * Real.sin a.re * Real.sin b.re * Real.sinh b.im -
      Real.sin (k * a.re) * Real.cosh (k * a.im) * Real.cos a.re ^ 2) * Real.cosh_sq a.im -
    (Real.cos b.re * Real.cosh b.im * Real.sinh a.im * Real.cosh a.im +
      Real.sin (k * a.re) * Real.cosh (k * a.im) * Real.sinh a.im ^ 2) *
        Real.sin_sq_add_cos_sq a.re

/-- Either the real part of the colour of a band is small, or its imaginary part is. -/
theorem re_le_pi_or (h : sin (k * a) * cos a = I * sin a * cos b) (hk : k * a.re ≤ 3 * π / 2)
    (ha : a.im < 0) (hb : 0 < Real.cos b.re) :
    k * a.re ≤ π ∨ Real.sinh a.im ^ 2 * Real.cos b.re ^ 2 ≤
      Real.cos a.re ^ 2 * (1 - Real.cos a.re ^ 2) * (1 - Real.cos b.re ^ 2) *
        Real.sinh b.im ^ 2 := by
  refine or_iff_not_imp_left.2 fun hk' => ?_
  have h1 : 0 ≤ Real.sin (k * a.re - π) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  rw [Real.sin_sub_pi, neg_nonneg] at h1
  have h2 := sin_mul_cosh_eq h
  have h3 : 0 ≤ Real.cosh (k * a.im) * (Real.cos a.re ^ 2 + Real.sinh a.im ^ 2) := by
    positivity
  have h4 : 0 ≤ -Real.sinh a.im * Real.cosh a.im * Real.cos b.re * Real.cosh b.im := by
    have := neg_pos.2 (Real.sinh_neg_iff.2 ha)
    positivity
  have h5 := pow_le_pow_left₀ h4 (show _ ≤ -(Real.sin a.re * Real.cos a.re * Real.sin b.re *
    Real.sinh b.im) by linarith [mul_nonpos_of_nonpos_of_nonneg h1 h3]) 2
  rw [← Real.sin_sq, ← Real.sin_sq]
  calc _ ≤ Real.sinh a.im ^ 2 * Real.cos b.re ^ 2 * (Real.cosh a.im * Real.cosh b.im) ^ 2 := by
        refine le_mul_of_one_le_right (by positivity) ?_
        exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _))
    _ ≤ _ := by linarith

/-- The height of the third colour. -/
theorem sinh_sq_le (h : sin s = sin a * sin b) :
    Real.sinh s.im ^ 2 ≤ Real.sinh b.im ^ 2 +
      Real.sinh a.im ^ 2 * (1 - Real.cos b.re ^ 2 + Real.sinh b.im ^ 2) := by
  have h1 : cos s ^ 2 = cos b ^ 2 + sin b ^ 2 * cos a ^ 2 := by
    rw [cos_sq' s, h]
    linear_combination -sin_sq_add_cos_sq b - sin b ^ 2 * sin_sq_add_cos_sq a
  have h2 := norm_add_le (cos b ^ 2) (sin b ^ 2 * cos a ^ 2)
  rw [← h1, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_cos_sq, norm_cos_sq, norm_cos_sq,
    norm_sin_sq] at h2
  have h3 := congrArg (fun z => ‖z‖ ^ 2) h
  simp only [norm_mul, mul_pow, norm_sin_sq] at h3
  linarith

end Band

section Heights

variable {S T X Y : ℝ}

/-- The equation of the second band bounds its height. -/
theorem mul_le_of_equations {A b c : ℝ} (hA : 0 ≤ A) (hS : 0 ≤ S) (hT : 0 ≤ T) (hb : 0 ≤ b)
    (hY : 1 / 2 ≤ Y) (hY1 : Y ≤ 1) (h₁ : A * (X + S) ≤ (1 - X + S) * (Y + T))
    (h₂ : b * T * (Y + T) ≤ (1 - Y + T) * (X + S)) (hc : c * (1 + 2 * S) ≤ b * (A + 1 / 2)) :
    c * T ≤ 1 - Y + T := by
  have hF : 0 < Y + T := by positivity
  have hD : 0 ≤ 1 - Y + T := by linarith
  have h : b * T * (A + (Y + T)) ≤ (1 - Y + T) * (1 + 2 * S) := by
    refine le_of_mul_le_mul_right ?_ hF
    nlinarith [mul_le_mul_of_nonneg_right h₂ (add_nonneg hA hF.le),
      mul_le_mul_of_nonneg_left h₁ hD]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 1 + 2 * S)
  nlinarith [mul_le_mul_of_nonneg_left hc hT, mul_nonneg hb hT]

/-- The bound for bands with at least three and six half twists. -/
theorem add_le_of_three_six (hS : 0 ≤ S) (hT : 0 ≤ T) (hX : 1 / 4 ≤ X) (hY : 1 / 2 ≤ Y)
    (hY1 : Y ≤ 1) (h₁ : S * (3 + 4 * S) ^ 2 * (X + S) ≤ (1 - X + S) * (Y + T))
    (h₂ : 36 * T * (Y + T) ≤ (1 - Y + T) * (X + S)) :
    S + 2 * T + S * (1 - Y + T) ≤ 197 / 1000 := by
  have h (c : ℝ) := mul_le_of_equations (c := c) (by positivity) hS hT (by norm_num) hY hY1 h₁ h₂
  have h₃ : S * (3 + 4 * S) ^ 2 * (1 / 4 + S) ≤ (3 / 4 + S) * (Y + T) := by
    nlinarith [mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ S * (3 + 4 * S) ^ 2),
      mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ Y + T)]
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - Y + T := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by linarith
  have hDT : D ≤ 1 / 2 + T := by linarith
  rw [← hD] at h ⊢
  rw [show Y + T = 1 + 2 * T - D by linarith] at h₃
  clear h₁ h₂
  rcases le_total S (1 / 20) with hs | hs
  · have := h 18 (by nlinarith [pow_nonneg hS 3])
    nlinarith
  rcases le_total S (1 / 10) with hs' | hs'
  · have := h 31 (by nlinarith [pow_nonneg hS 3])
    nlinarith
  · have := h 49 (by nlinarith [pow_nonneg hS 3])
    have : D ≤ 1357 / 1000 - 789 / 100 * S := by
      by_contra! hlt
      have h₄ : (3 / 4 + S) * (47 * D) ≤ 49 * (3 / 4 + S - S * (3 + 4 * S) ^ 2 * (1 / 4 + S)) := by
        nlinarith
      nlinarith [mul_lt_mul_of_pos_left hlt (by positivity : 0 < 3 / 4 + S),
        mul_nonneg (sq_nonneg (S - 1 / 8)) (sub_nonneg.2 hs'), sq_nonneg (S - 1 / 8),
        mul_nonneg (sq_nonneg (S - 1 / 8)) (sq_nonneg S)]
    nlinarith [mul_le_mul_of_nonneg_left this hS, sq_nonneg (S - 1 / 8)]

/-- The bound for two bands with at least four half twists. -/
theorem add_le_of_four_four (hS : 0 ≤ S) (hT : 0 ≤ T) (hX : 146 / 1000 ≤ X) (hY : 1 / 2 ≤ Y)
    (hY1 : Y ≤ 1)
    (h₁ : 16 * S * (1 + S) * (1 + 2 * S) ^ 2 * (X + S) ≤ (1 - X + S) * (Y + T))
    (h₂ : 16 * T * (Y + T) ≤ (1 - Y + T) * (X + S)) :
    S + 2 * T + S * (1 - Y + T) ≤ 197 / 1000 := by
  have h (c : ℝ) := mul_le_of_equations (c := c) (by positivity) hS hT (by norm_num) hY hY1 h₁ h₂
  have h₃ : 16 * S * (1 + S) * (1 + 2 * S) ^ 2 * (146 / 1000 + S) ≤
      (854 / 1000 + S) * (Y + T) := by
    nlinarith [mul_le_mul_of_nonneg_left hX
      (by positivity : 0 ≤ 16 * S * (1 + S) * (1 + 2 * S) ^ 2),
      mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ Y + T)]
  obtain ⟨D, hD⟩ : ∃ D, D = 1 - Y + T := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by linarith
  have hDT : D ≤ 1 / 2 + T := by linarith
  rw [← hD] at h ⊢
  rw [show Y + T = 1 + 2 * T - D by linarith] at h₃
  clear h₁ h₂
  rcases le_total S (2 / 100) with hs | hs
  · have := h 8 (by nlinarith [pow_nonneg hS 3, pow_nonneg hS 4])
    nlinarith
  rcases le_total S (5 / 100) with hs' | hs'
  · have := h 12 (by nlinarith [pow_nonneg hS 3, pow_nonneg hS 4])
    nlinarith
  rcases le_total S (85 / 1000) with hs'' | hs''
  · have := h 18 (by nlinarith [pow_nonneg hS 3, pow_nonneg hS 4])
    nlinarith
  · have := h 34 (by nlinarith [pow_nonneg hS 3, pow_nonneg hS 4])
    have : D ≤ 156 / 100 - 118 / 10 * S := by
      by_contra! hlt
      have h₄ : (854 / 1000 + S) * (32 * D) ≤
          34 * (854 / 1000 + S - 16 * S * (1 + S) * (1 + 2 * S) ^ 2 * (146 / 1000 + S)) := by
        nlinarith
      nlinarith [mul_lt_mul_of_pos_left hlt (by positivity : 0 < 854 / 1000 + S),
        mul_nonneg (sq_nonneg (S - 1 / 10)) (sub_nonneg.2 hs''), sq_nonneg (S - 1 / 10),
        mul_nonneg (sq_nonneg (S - 1 / 10)) (sq_nonneg S),
        mul_nonneg (sq_nonneg (S - 1 / 10)) (pow_nonneg hS 3)]
    nlinarith [mul_le_mul_of_nonneg_left this hS, sq_nonneg (S - 1 / 10)]

/-- The bound for an angle. -/
theorem abs_le_of_mul_le {k K x c : ℝ} (hK : 0 < K) (hk : K ≤ |k|) (h0 : 0 ≤ k * x)
    (h : k * x ≤ K * c) : |x| ≤ c := by
  refine le_of_mul_le_mul_left ?_ hK
  rw [← abs_of_nonneg h0, abs_mul] at h
  exact (mul_le_mul_of_nonneg_right hk (abs_nonneg x)).trans h

/-- Cosines of small angles are large. -/
theorem le_cos_sq {x c : ℝ} (h : |x| ≤ c) (hc : c ≤ π / 2) :
    (1 + Real.cos (2 * c)) / 2 ≤ Real.cos x ^ 2 := by
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (2 * x)) (by linarith)
    (show |2 * x| ≤ 2 * c by rw [abs_mul, abs_two]; linarith)
  rw [Real.cos_abs, Real.cos_two_mul x] at h2
  linarith

/-- The square of the hyperbolic sine of the double. -/
theorem sinh_two_mul_sq (x : ℝ) :
    Real.sinh (2 * x) ^ 2 = 4 * Real.sinh x ^ 2 * (1 + Real.sinh x ^ 2) := by
  rw [Real.sinh_two_mul]
  linear_combination 4 * Real.sinh x ^ 2 * Real.cosh_sq x

/-- The square of the hyperbolic sine grows. -/
theorem sinh_mul_sq_le {k K x : ℝ} (hK : 0 ≤ K) (hk : K ≤ |k|) :
    Real.sinh (K * x) ^ 2 ≤ Real.sinh (k * x) ^ 2 := by
  rw [sq_le_sq, Real.abs_sinh, Real.abs_sinh, Real.sinh_le_sinh, abs_mul, abs_mul,
    abs_of_nonneg hK]
  gcongr

/-- **The heights of the colours** of two bands. -/
theorem sum_sinh_sq_le {k l : ℝ} {a b s : ℂ} (h₁ : sin (k * a) * cos a = I * sin a * cos b)
    (h₂ : sin (l * b) * cos b = I * sin b * cos a) (hs : sin s = sin a * sin b)
    (ha : a.im < 0) (hb : b.im < 0) (hka : k * a.re ∈ Icc (π / 2) (3 * π / 2))
    (hlb : l * b.re ∈ Icc (π / 2) (3 * π / 2)) (hkl : 3 ≤ |k| ∧ 6 ≤ |l| ∨ 4 ≤ |k| ∧ 4 ≤ |l|) :
    Real.sinh a.im ^ 2 + Real.sinh b.im ^ 2 + Real.sinh s.im ^ 2 ≤ 197 / 1000 := by
  have hπ := Real.pi_pos
  have m1 := sinh_sq_mul_le h₁
  have m2 := sinh_sq_mul_le h₂
  have w1 := sinh_sq_le hs
  have w2 := sinh_sq_le (hs.trans (mul_comm _ _))
  have r1 := re_le_pi_or h₁ hka.2 ha
  have r2 := re_le_pi_or h₂ hlb.2 hb
  have hka0 : 0 ≤ k * a.re := by linarith [hka.1]
  have hlb0 : 0 ≤ l * b.re := by linarith [hlb.1]
  have hS := sq_nonneg (Real.sinh a.im)
  have hT := sq_nonneg (Real.sinh b.im)
  have hX := Real.cos_sq_le_one a.re
  have hY := Real.cos_sq_le_one b.re
  rcases hkl with ⟨hk, hl⟩ | ⟨hk, hl⟩
  · have b1 : |b.re| ≤ π / 4 := abs_le_of_mul_le (by norm_num) hl hlb0 (by linarith [hlb.2])
    have b2 := le_cos_sq b1 (by linarith)
    rw [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two, add_zero] at b2
    have g1 := (sinh_mul_sq_le (x := a.im) (by norm_num) hk).trans' (le_of_eq
      (show Real.sinh a.im ^ 2 * (3 + 4 * Real.sinh a.im ^ 2) ^ 2 = _ by
        rw [Real.sinh_three_mul]; ring))
    have g2 : 36 * Real.sinh b.im ^ 2 ≤ Real.sinh (l * b.im) ^ 2 := by
      refine (sinh_mul_sq_le (x := b.im) (by norm_num) hl).trans' ?_
      rw [show 6 * b.im = 2 * (3 * b.im) by ring, sinh_two_mul_sq, Real.sinh_three_mul]
      have h9 : 9 * Real.sinh b.im ^ 2 ≤ (4 * Real.sinh b.im ^ 3 + 3 * Real.sinh b.im) ^ 2 := by
        nlinarith [pow_nonneg hT 2, pow_nonneg hT 3]
      nlinarith [sq_nonneg ((4 * Real.sinh b.im ^ 3 + 3 * Real.sinh b.im) ^ 2)]
    replace m1 := m1.trans' (mul_le_mul_of_nonneg_right g1 (by positivity))
    replace m2 := m2.trans' (mul_le_mul_of_nonneg_right g2 (by positivity))
    rcases r1 (Real.cos_pos_of_mem_Ioo (abs_lt.1 (b1.trans_lt (by linarith)))) with c1 | c1
    · have a1 : |a.re| ≤ π / 3 := abs_le_of_mul_le (by norm_num) hk hka0 (by linarith)
      have a2 := le_cos_sq a1 (by linarith)
      rw [show 2 * (π / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at a2
      linarith [add_le_of_three_six hS hT (by linarith) b2 hY m1 m2]
    · clear m1 w2 r1 r2 g1 g2 h₁ h₂
      generalize Real.sinh a.im ^ 2 = S at *
      generalize Real.sinh b.im ^ 2 = T at *
      generalize Real.cos b.re ^ 2 = Y at *
      generalize Real.cos a.re ^ 2 = X at *
      have e1 : S ≤ T / 4 := by
        have : X * (1 - X) * (1 - Y) ≤ 1 / 4 * (1 / 2) := by
          gcongr
          · nlinarith [sq_nonneg (X - 1 / 2)]
          · linarith
        nlinarith [mul_le_mul_of_nonneg_right this hT]
      have e2 : 36 * T ≤ 1 + T / 4 := by
        refine le_of_mul_le_mul_right (m2.trans ?_) (by positivity : 0 < Y + T)
        rw [mul_comm]
        gcongr
        linarith
      nlinarith
  · have growth {k x : ℝ} (hk : 4 ≤ |k|) : 16 * Real.sinh x ^ 2 * (1 + Real.sinh x ^ 2) *
        (1 + 2 * Real.sinh x ^ 2) ^ 2 ≤ Real.sinh (k * x) ^ 2 := by
      refine (sinh_mul_sq_le (x := x) (by norm_num) hk).trans' (le_of_eq ?_)
      rw [show 4 * x = 2 * (2 * x) by ring, sinh_two_mul_sq, sinh_two_mul_sq]
      ring
    have growth' {k x : ℝ} (hk : 4 ≤ |k|) : 16 * Real.sinh x ^ 2 ≤ Real.sinh (k * x) ^ 2 := by
      refine (growth hk).trans' ?_
      have := sq_nonneg (Real.sinh x)
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith)
        (one_le_pow₀ (by linarith)))
    have e : (146 / 1000 : ℝ) ≤ (1 + Real.cos (2 * (3 * π / 8))) / 2 := by
      rw [show 2 * (3 * π / 8) = π - π / 4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four]
      have : √2 ≤ 1.415 := Real.sqrt_le_iff.2 (by norm_num)
      linarith
    have a1 : |a.re| ≤ 3 * π / 8 := abs_le_of_mul_le (by norm_num) hk hka0 (by linarith [hka.2])
    have b1 : |b.re| ≤ 3 * π / 8 := abs_le_of_mul_le (by norm_num) hl hlb0 (by linarith [hlb.2])
    have a2 := e.trans (le_cos_sq a1 (by linarith))
    have b2 := e.trans (le_cos_sq b1 (by linarith))
    have half {k x : ℝ} (hk : 4 ≤ |k|) (h0 : 0 ≤ k * x) (h : k * x ≤ π) :
        1 / 2 ≤ Real.cos x ^ 2 := by
      have := le_cos_sq (abs_le_of_mul_le (c := π / 4) (by norm_num) hk h0 (by linarith))
        (by linarith)
      rwa [show 2 * (π / 4) = π / 2 by ring, Real.cos_pi_div_two, add_zero] at this
    rcases r2 (Real.cos_pos_of_mem_Ioo (abs_lt.1 (a1.trans_lt (by linarith)))) with c2 | c2
    · linarith [add_le_of_four_four hS hT a2 (half hl hlb0 c2) hY
        (m1.trans' (mul_le_mul_of_nonneg_right (growth hk) (by positivity)))
        (m2.trans' (mul_le_mul_of_nonneg_right (growth' hl) (by positivity)))]
    rcases r1 (Real.cos_pos_of_mem_Ioo (abs_lt.1 (b1.trans_lt (by linarith)))) with c1 | c1
    · linarith [add_le_of_four_four hT hS b2 (half hk hka0 c1) hX
        (m2.trans' (mul_le_mul_of_nonneg_right (growth hl) (by positivity)))
        (m1.trans' (mul_le_mul_of_nonneg_right (growth' hk) (by positivity)))]
    · have hS' := pow_pos (neg_pos.2 (Real.sinh_neg_iff.2 ha)) 2
      have e1 : (1 - Real.cos a.re ^ 2) * (1 - Real.cos b.re ^ 2) ≤ 9 / 10 := by nlinarith
      have e2 := mul_le_mul_of_nonneg_right e1 (mul_nonneg hS (sq_nonneg (Real.cos b.re)))
      have e3 := mul_le_mul_of_nonneg_right e1 (mul_nonneg hT (sq_nonneg (Real.cos a.re)))
      rw [neg_sq] at hS'
      nlinarith

end Heights

/-- **The imaginary parts of the corners** at the saddle of a double twist knot are small. -/
theorem IsCritical.sum_sq_im_corner_le {k l : ℝ} {w₁ w₂ : ℂ} (h : IsCritical k l 1 1 w₁ w₂)
    (hkl : 3 ≤ |k| ∧ 6 ≤ |l| ∨ 4 ≤ |k| ∧ 4 ≤ |l|) :
    ∑ i, (corner (simplexPoint w₁ w₂) i).im ^ 2 ≤ 1 / 50 := by
  have hπ := Real.pi_pos
  obtain ⟨u, hu⟩ : ∃ u, u = (w₁ + w₂) / 2 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (innerSlope w₂ - innerSlope w₁) / (2 * π * I) := ⟨_, rfl⟩
  have hs := sin_thirdColour h.re_mem_fst h.re_mem_snd hu hv rfl
  rw [sum_sq_im_corner h.re_mem_fst h.re_mem_snd hu hv rfl]
  generalize thirdColour w₁ w₂ = s at *
  obtain ⟨e₁, e₂⟩ := h.sin_mul_cos hu hv
  have h₁ := h.im_add_neg
  have h₂ := h.re_innerSlope_lt
  have h₃ := congrArg im h.add_eq
  have h₄ := congrArg im h.sub_eq
  rw [eq_div_iff two_pi_I_ne_zero] at hv
  rw [eq_div_iff two_ne_zero] at hu
  have h₅ := congrArg re hu
  have h₆ := congrArg im hu
  have h₇ := congrArg re hv
  have h₈ := congrArg im hv
  simp only [add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
    re_ofNat, im_ofNat, ofReal_one, mul_zero, zero_mul, mul_one, sub_zero, zero_sub, add_zero,
    zero_add] at h₁ h₃ h₄ h₅ h₆ h₇ h₈
  have i₁ := abs_le.1 (abs_im_innerSlope_le h.re_mem_fst)
  have i₂ := abs_le.1 (abs_im_innerSlope_le h.re_mem_snd)
  have j₁ := h.re_mem_fst
  have j₂ := h.re_mem_snd
  have hu₁ : k * (π * u.re) = π - ((innerSlope w₁).im + (innerSlope w₂).im) / 2 := by
    linear_combination h₃ / 2 + π * k / 2 * h₅
  have hv₁ : l * (π * v.re) = π - π * ((w₁.re - w₂.re) / 2) := by
    linear_combination h₄ / 2 + l / 2 * h₈
  have h₉ := sum_sinh_sq_le e₁ e₂ hs (by rw [im_ofReal_mul]; nlinarith)
    (by rw [im_ofReal_mul]; nlinarith)
    (by rw [re_ofReal_mul, hu₁]; constructor <;> linarith)
    (by rw [re_ofReal_mul, hv₁]; constructor <;> nlinarith [j₁.1, j₁.2, j₂.1, j₂.2]) hkl
  have hsq (z : ℂ) : π ^ 2 * z.im ^ 2 ≤ Real.sinh (π * z).im ^ 2 := by
    rw [← mul_pow, im_ofReal_mul, sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  have hπ' : 985 / 100 ≤ π ^ 2 := by nlinarith [Real.pi_gt_d2]
  refine le_of_mul_le_mul_left ?_ (show 0 < π ^ 2 by positivity)
  linarith [hsq u, hsq v, hsq s]

end KashaevVolumeConjecture.DoubleTwist

end
