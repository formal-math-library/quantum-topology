import Canon.VolumeConjecture.Modularity.Proofs.Effective.ExponentBound

/-!
# Taylor bounds of the dilogarithm in the strip

On a segment in the strip `0 < Re t < 1` the derivatives of the dilogarithm are `-logTerm`,
`-logTermDeriv`, `π² / sin² (π t)` and `-2π³ cos (π t) / sin³ (π t)`.  Their moduli are bounded by
lower bounds of `sin (π Re t)` at the two ends, as the sine is concave there, and so are the
remainders of the expansions at one end, with explicit constants.

## Main results

* `VolumeConjecture.Expansion.norm_logTermDeriv_le`
* `VolumeConjecture.Expansion.hasDerivAt_logTermDeriv`
* `VolumeConjecture.Expansion.norm_dilog_add_sub_le`: to second order.
* `VolumeConjecture.Expansion.norm_logTerm_add_sub_le`: the logarithm to second order.
* `VolumeConjecture.Expansion.norm_dilog_taylor_of_bound`: to fourth order from an affine bound.
* `VolumeConjecture.Expansion.norm_dilog_taylor_le`, `norm_dilog_taylor_le_of_height`: to fourth
  order.
-/

noncomputable section

open Complex Set Canon Canon.QuantumDilog
open Canon.FiveTwo (logTerm logTermDeriv hasDerivAt_dilog hasDerivAt_logTerm)
open scoped Real

namespace VolumeConjecture.Expansion

/-- The modulus of the sine squared. -/
theorem norm_sin_pi_mul_sq (t : ℂ) :
    ‖sin (π * t)‖ ^ 2 = Real.sin (π * t.re) ^ 2 + Real.sinh (π * t.im) ^ 2 := by
  conv_lhs => rw [show (π : ℂ) * t = (π * t.re : ℝ) + (π * t.im : ℝ) * I by
    apply Complex.ext <;> simp]
  rw [Complex.sq_norm, sin_add_mul_I, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh,
    ← ofReal_mul, ← ofReal_mul, normSq_add_mul_I, mul_pow, mul_pow, Real.cosh_sq]
  linear_combination (Real.sinh (π * t.im) ^ 2) * Real.sin_sq_add_cos_sq (π * t.re)

/-- The sine of `π t` in the strip is not zero. -/
theorem sin_pi_mul_ne_zero {t : ℂ} (h0 : 0 < t.re) (h1 : t.re < 1) : sin (π * t) ≠ 0 := fun h => by
  have hs : 0 < Real.sin (π * t.re) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0) (mul_lt_of_lt_one_right Real.pi_pos h1)
  have := norm_sin_pi_mul_sq t
  rw [h, norm_zero] at this
  nlinarith [sq_nonneg (Real.sinh (π * t.im))]

/-- The derivative of the logarithm as a quotient by the sine. -/
theorem logTermDeriv_eq (t : ℂ) : logTermDeriv t = π * exp (π * t * I) / sin (π * t) := by
  have h1 : exp (-(π * t * I)) * exp (π * t * I) = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hd : 1 - exp (2 * π * I * t) = -2 * I * exp (π * t * I) * sin (π * t) := by
    rw [sin, show 2 * π * I * t = π * t * I + π * t * I by ring, exp_add, neg_mul (π * t) I]
    linear_combination (exp (-(π * t * I)) * exp (π * t * I) - exp (π * t * I) * exp (π * t * I)) *
      I_mul_I - h1
  have he : exp (2 * π * I * t) = exp (π * t * I) * exp (π * t * I) := by
    rw [← exp_add]; ring_nf
  rw [logTermDeriv, hd, he,
    show -(exp (π * t * I) * exp (π * t * I) * (2 * π * I)) =
      -2 * I * exp (π * t * I) * (π * exp (π * t * I)) by ring,
    mul_div_mul_left _ _ (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (exp_ne_zero _))]

/-- A bound of the derivative of the logarithm. -/
theorem norm_logTermDeriv_le {t : ℂ} {s y : ℝ} (hs : 0 < s) (hst : s ≤ Real.sin (π * t.re))
    (hy : y ≤ t.im) : ‖logTermDeriv t‖ ≤ π * Real.exp (-(π * y)) / s := by
  have hle : s ≤ ‖sin (π * t)‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [norm_sin_pi_mul_sq]
    nlinarith [sq_nonneg (Real.sinh (π * t.im))]
  rw [logTermDeriv_eq, norm_div, norm_mul, norm_exp, norm_real, Real.norm_eq_abs,
    abs_of_pos Real.pi_pos]
  refine div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
    Real.pi_pos.le) hs hle
  simp
  nlinarith [Real.pi_pos]

/-- The second derivative of the logarithm. -/
theorem hasDerivAt_logTermDeriv {t : ℂ} (h0 : 0 < t.re) (h1 : t.re < 1) :
    HasDerivAt logTermDeriv (-(π : ℂ) ^ 2 / sin (π * t) ^ 2) t := by
  have hsin := sin_pi_mul_ne_zero h0 h1
  have hd : HasDerivAt (fun u : ℂ => π * exp (π * u * I) / sin (π * u))
      ((π * (exp (π * t * I) * (π * I)) * sin (π * t) -
        π * exp (π * t * I) * (cos (π * t) * π)) / sin (π * t) ^ 2) t := by
    have hS : HasDerivAt (fun u : ℂ => sin (π * u)) (cos (π * t) * π) t := by
      simpa using ((hasDerivAt_id t).const_mul (π : ℂ)).csin
    exact (((((hasDerivAt_id t).const_mul (π : ℂ)).mul_const I).cexp.const_mul (π : ℂ)).div hS
      hsin).congr_deriv (by simp)
  rw [show logTermDeriv = fun u : ℂ => π * exp (π * u * I) / sin (π * u) from
    funext logTermDeriv_eq]
  refine hd.congr_deriv (congrArg (· / sin (π * t) ^ 2) ?_)
  have h : exp (π * t * I) * (cos (π * t) - sin (π * t) * I) = 1 := by
    rw [exp_mul_I]
    linear_combination sin_sq_add_cos_sq (π * t) - sin (π * t) ^ 2 * I_mul_I
  linear_combination -(π : ℂ) ^ 2 * h

/-- The third derivative of the logarithm. -/
theorem hasDerivAt_neg_pi_sq_div_sin_sq {t : ℂ} (h0 : 0 < t.re) (h1 : t.re < 1) :
    HasDerivAt (fun u : ℂ => -(π : ℂ) ^ 2 / sin (π * u) ^ 2)
      (2 * (π : ℂ) ^ 3 * cos (π * t) / sin (π * t) ^ 3) t := by
  have hsin := sin_pi_mul_ne_zero h0 h1
  have hs : HasDerivAt (fun u : ℂ => sin (π * u) ^ 2) (2 * sin (π * t) * (cos (π * t) * π)) t := by
    simpa using (((hasDerivAt_id t).const_mul (π : ℂ)).csin).fun_pow 2
  refine ((hasDerivAt_const t (-(π : ℂ) ^ 2)).div hs (pow_ne_zero _ hsin)).congr_deriv ?_
  field_simp
  ring

/-- A bound of the third derivative of the logarithm. -/
theorem norm_cos_div_sin_pow_three_le {t : ℂ} {s : ℝ} (hs : 0 < s)
    (hst : s ≤ Real.sin (π * t.re)) : ‖cos (π * t) / sin (π * t) ^ 3‖ ≤ 1 / s ^ 3 := by
  have hsq := norm_sin_pi_mul_sq t
  set σ := Real.sin (π * t.re)
  set h := Real.sinh (π * t.im)
  have hσ : 0 < σ := hs.trans_le hst
  have hσ1 : σ ≤ 1 := Real.sin_le_one _
  have hcos : ‖cos (π * t)‖ ^ 2 ≤ 1 + h ^ 2 := by
    conv_lhs => rw [show (π : ℂ) * t = (π * t.re : ℝ) + (π * t.im : ℝ) * I by
      apply Complex.ext <;> simp]
    rw [Complex.sq_norm, cos_add_mul_I, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh,
      sub_eq_add_neg, ← ofReal_mul, ← neg_mul, ← ofReal_mul, ← ofReal_neg, normSq_add_mul_I,
      neg_sq, mul_pow, mul_pow, Real.cosh_sq]
    nlinarith [Real.sin_sq_add_cos_sq (π * t.re), sq_nonneg σ, sq_nonneg h]
  have key : σ ^ 6 * (1 + h ^ 2) ≤ (‖sin (π * t)‖ ^ 2) ^ 3 := by
    rw [hsq]
    have h1 : σ ^ 2 * (1 + h ^ 2) ≤ σ ^ 2 + h ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg h) (show (0 : ℝ) ≤ 1 - σ ^ 2 by nlinarith)]
    calc σ ^ 6 * (1 + h ^ 2) ≤ σ ^ 6 * (1 + h ^ 2) ^ 3 :=
          mul_le_mul_of_nonneg_left (le_self_pow₀ (by nlinarith) (by norm_num)) (by positivity)
      _ = (σ ^ 2 * (1 + h ^ 2)) ^ 3 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 3
  rw [norm_div, norm_pow, div_le_div_iff₀ (pow_pos (norm_pos_iff.2 ?_) 3) (pow_pos hs 3), one_mul]
  · refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    calc (‖cos (π * t)‖ * s ^ 3) ^ 2 = ‖cos (π * t)‖ ^ 2 * (s ^ 3) ^ 2 := mul_pow _ _ _
      _ ≤ (1 + h ^ 2) * (σ ^ 3) ^ 2 :=
          mul_le_mul hcos (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hs.le hst 3) 2)
            (by positivity) (by positivity)
      _ ≤ _ := by linarith [key]
  · intro h0
    rw [h0, norm_zero] at hsq
    nlinarith [sq_nonneg h]

/-- A bound of the third derivative of the logarithm away from the real axis. -/
theorem norm_cos_div_sin_pow_three_le_of_height {t : ℂ} {s h : ℝ} (hs : 0 < s)
    (hst : s ≤ Real.sin (π * t.re)) (hh : 0 ≤ h) (hht : h ≤ |Real.sinh (π * t.im)|) :
    ‖cos (π * t) / sin (π * t) ^ 3‖ ≤
      Real.sqrt (1 + h ^ 2) / Real.sqrt (s ^ 2 + h ^ 2) ^ 3 := by
  set H := Real.sinh (π * t.im)
  have hcos : ‖cos (π * t)‖ ≤ Real.sqrt (1 + H ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    conv_lhs => rw [show (π : ℂ) * t = (π * t.re : ℝ) + (π * t.im : ℝ) * I by
      apply Complex.ext <;> simp]
    rw [Complex.sq_norm, cos_add_mul_I, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh,
      sub_eq_add_neg, ← ofReal_mul, ← neg_mul, ← ofReal_mul, ← ofReal_neg, normSq_add_mul_I,
      neg_sq, mul_pow, mul_pow, Real.cosh_sq]
    nlinarith [Real.sin_sq_add_cos_sq (π * t.re), sq_nonneg (Real.sin (π * t.re)), sq_nonneg H]
  have hH : h ^ 2 ≤ H ^ 2 := by
    rw [← sq_abs H]; exact pow_le_pow_left₀ hh hht 2
  have hsin : ‖sin (π * t)‖ = Real.sqrt (Real.sin (π * t.re) ^ 2 + H ^ 2) := by
    rw [← norm_sin_pi_mul_sq, Real.sqrt_sq (norm_nonneg _)]
  have hq : (0 : ℝ) < s ^ 2 + h ^ 2 := add_pos_of_pos_of_nonneg (pow_pos hs 2) (sq_nonneg h)
  have hQ : s ^ 2 + h ^ 2 ≤ Real.sin (π * t.re) ^ 2 + H ^ 2 :=
    add_le_add (pow_le_pow_left₀ hs.le hst 2) hH
  rw [norm_div, norm_pow, hsin]
  set Q := Real.sin (π * t.re) ^ 2 + H ^ 2
  set q := s ^ 2 + h ^ 2
  have hQ0 : 0 < Q := hq.trans_le hQ
  have key : (1 + H ^ 2) * q ≤ (1 + h ^ 2) * Q := by
    have h1 : s ^ 2 ≤ 1 := pow_le_one₀ hs.le (hst.trans (Real.sin_le_one _))
    have h2 : s ^ 2 ≤ Real.sin (π * t.re) ^ 2 := pow_le_pow_left₀ hs.le hst 2
    have e1 := mul_nonneg (sub_nonneg.2 hH) (sub_nonneg.2 h1)
    have e2 := mul_nonneg (sub_nonneg.2 h2) (show (0 : ℝ) ≤ 1 + h ^ 2 by positivity)
    simp only [Q, q]
    linarith
  rw [div_le_div_iff₀ (pow_pos (Real.sqrt_pos.2 hQ0) 3) (pow_pos (Real.sqrt_pos.2 hq) 3)]
  calc ‖cos (π * t)‖ * Real.sqrt q ^ 3 ≤ Real.sqrt (1 + H ^ 2) * Real.sqrt q ^ 3 :=
        mul_le_mul_of_nonneg_right hcos (by positivity)
    _ = Real.sqrt ((1 + H ^ 2) * q) * Real.sqrt q ^ 2 := by
        rw [Real.sqrt_mul (by positivity)]; ring
    _ ≤ Real.sqrt ((1 + h ^ 2) * Q) * Real.sqrt Q ^ 2 := by
        refine mul_le_mul (Real.sqrt_le_sqrt key) (pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (Real.sqrt_le_sqrt hQ) 2) (by positivity) (by positivity)
    _ = _ := by rw [Real.sqrt_mul (by positivity)]; ring

/-- A bound of a function on `[0, 1]` from one of its derivative, both zero at `0`. -/
theorem norm_le_of_norm_deriv_le {g g' : ℝ → ℂ} {p p' : ℝ → ℝ}
    (hg : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' r) r) (hg0 : g 0 = 0)
    (hp : ∀ r, HasDerivAt p (p' r) r) (hp0 : p 0 = 0)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, ‖g' r‖ ≤ p' r) : ∀ r ∈ Icc (0 : ℝ) 1, ‖g r‖ ≤ p r :=
  image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun r hr => (hg r hr).continuousAt.continuousWithinAt)
    (fun r hr => (hg r (Ico_subset_Icc_self hr)).hasDerivWithinAt) (by simp [hg0, hp0]) hp
    fun r hr => h r (Ico_subset_Icc_self hr)

section Segment

variable {a e : ℂ}

/-- The points of a segment in the strip. -/
theorem re_add_mul_mem (ha : a.re ∈ Ioo (0 : ℝ) 1) (hb : (a + e).re ∈ Ioo (0 : ℝ) 1) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : (a + r * e).re ∈ Ioo (0 : ℝ) 1 := by
  have h : (a + r * e).re = (1 - r) • a.re + r • (a + e).re := by simp; ring
  rw [h]
  exact convex_Ioo (0 : ℝ) 1 ha hb (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)

/-- The sine is concave along a segment in the strip. -/
theorem le_sin_pi_re_add_mul (ha : a.re ∈ Ioo (0 : ℝ) 1) (hb : (a + e).re ∈ Ioo (0 : ℝ) 1)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (1 - r) * Real.sin (π * a.re) + r * Real.sin (π * (a + e).re) ≤
      Real.sin (π * (a + r * e).re) := by
  have hI : ∀ x ∈ Ioo (0 : ℝ) 1, π * x ∈ Icc (0 : ℝ) π := fun x hx =>
    ⟨mul_nonneg Real.pi_pos.le hx.1.le, mul_le_of_le_one_right Real.pi_pos.le hx.2.le⟩
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (hI _ ha) (hI _ hb) (sub_nonneg.2 hr.2) hr.1
    (sub_add_cancel 1 r)
  simp only [smul_eq_mul] at h
  refine h.trans_eq (congrArg Real.sin ?_)
  simp
  ring

/-- A lower bound at both ends holds on the segment. -/
theorem le_sin_pi_segment (ha : a.re ∈ Ioo (0 : ℝ) 1) (hb : (a + e).re ∈ Ioo (0 : ℝ) 1) {s : ℝ}
    (hsa : s ≤ Real.sin (π * a.re)) (hsb : s ≤ Real.sin (π * (a + e).re)) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : s ≤ Real.sin (π * (a + r * e).re) :=
  le_trans (by linarith [mul_le_mul_of_nonneg_left hsa (sub_nonneg.2 hr.2),
    mul_le_mul_of_nonneg_left hsb hr.1]) (le_sin_pi_re_add_mul ha hb hr)

/-- The derivative along a segment. -/
theorem hasDerivAt_comp_add_mul {f : ℂ → ℂ} {f' : ℂ} {r : ℝ}
    (h : HasDerivAt f f' (a + r * e)) :
    HasDerivAt (fun u : ℝ => f (a + u * e)) (f' * e) r := by
  have hl : HasDerivAt (fun z : ℂ => a + z * e) e (r : ℂ) := by
    simpa using ((hasDerivAt_id (r : ℂ)).mul_const e).const_add a
  exact (h.comp (r : ℂ) hl).comp_ofReal

/-- **The dilogarithm to second order.** -/
theorem norm_dilog_add_sub_le (ha : a.re ∈ Ioo (0 : ℝ) 1) (hb : (a + e).re ∈ Ioo (0 : ℝ) 1)
    {s y : ℝ} (hs : 0 < s) (hsa : s ≤ Real.sin (π * a.re))
    (hsb : s ≤ Real.sin (π * (a + e).re)) (hya : y ≤ a.im) (hyb : y ≤ (a + e).im) :
    ‖dilog (a + e) - dilog a + logTerm a * e‖ ≤
      π * Real.exp (-(π * y)) / (2 * s) * ‖e‖ ^ 2 := by
  set C := π * Real.exp (-(π * y)) / s * ‖e‖ ^ 2 with hC
  have hmem := fun r (hr : r ∈ Icc (0 : ℝ) 1) => re_add_mul_mem ha hb hr
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖-((logTerm (a + r * e) - logTerm a) * e)‖ ≤ C * r := by
    refine norm_le_of_norm_deriv_le (g' := fun r => -(logTermDeriv (a + r * e) * e * e))
      (p' := fun _ => C) (fun r hr => ?_) (by simp) (fun r => ?_) (by simp) fun r hr => ?_
    · exact (((hasDerivAt_comp_add_mul
        (hasDerivAt_logTerm (hmem r hr).1 (hmem r hr).2)).sub_const _).mul_const e).neg
    · simpa using (hasDerivAt_id r).const_mul C
    · have him : y ≤ (a + r * e).im := by
        have : (a + r * e).im = (1 - r) * a.im + r * (a + e).im := by simp; ring
        nlinarith [hr.1, hr.2]
      rw [norm_neg, norm_mul, norm_mul, mul_assoc, ← sq, hC]
      exact mul_le_mul_of_nonneg_right (norm_logTermDeriv_le hs
        (le_sin_pi_segment ha hb hsa hsb hr) him) (sq_nonneg _)
  have h0 := norm_le_of_norm_deriv_le
    (g := fun r : ℝ => dilog (a + r * e) - dilog a + logTerm a * (r * e))
    (p := fun r => C * r ^ 2 / 2) (fun r hr => ?_) (by simp) (fun r => ?_) (by simp) h1 1
      (by simp)
  · simp only [ofReal_one, one_mul, one_pow, mul_one] at h0
    refine h0.trans_eq ?_
    rw [hC]
    field_simp
  · refine (((hasDerivAt_comp_add_mul (hasDerivAt_dilog (hmem r hr).1 (hmem r hr).2)).sub_const
      _).add ((((hasDerivAt_id (r : ℂ)).comp_ofReal).mul_const e).const_mul _)).congr_deriv ?_
    ring
  · refine ((((hasDerivAt_id r).pow 2).const_mul C).div_const 2).congr_deriv ?_
    simp
    ring

/-- **The logarithm to second order.** -/
theorem norm_logTerm_add_sub_le (ha : a.re ∈ Ioo (0 : ℝ) 1) (hb : (a + e).re ∈ Ioo (0 : ℝ) 1)
    {s q : ℝ} (hs : 0 ≤ s) (hsa : s ≤ Real.sin (π * a.re))
    (hsb : s ≤ Real.sin (π * (a + e).re)) (hq : 0 < q)
    (hqs : ∀ u ∈ uIcc a.im (a + e).im, q ≤ s ^ 2 + Real.sinh (π * u) ^ 2) :
    ‖logTerm (a + e) - logTerm a - logTermDeriv a * e‖ ≤ π ^ 2 / (2 * q) * ‖e‖ ^ 2 := by
  set C := π ^ 2 / q * ‖e‖ ^ 2 with hC
  have hmem := fun r (hr : r ∈ Icc (0 : ℝ) 1) => re_add_mul_mem ha hb hr
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖(logTermDeriv (a + r * e) - logTermDeriv a) * e‖ ≤ C * r := by
    refine norm_le_of_norm_deriv_le
      (g' := fun r => -(π : ℂ) ^ 2 / sin (π * (a + r * e)) ^ 2 * e * e)
      (p' := fun _ => C) (fun r hr => ?_) (by simp) (fun r => ?_) (by simp) fun r hr => ?_
    · exact ((hasDerivAt_comp_add_mul
        (hasDerivAt_logTermDeriv (hmem r hr).1 (hmem r hr).2)).sub_const _).mul_const e
    · simpa using (hasDerivAt_id r).const_mul C
    · have hle : q ≤ ‖sin (π * (a + r * e))‖ ^ 2 := by
        rw [norm_sin_pi_mul_sq]
        refine (hqs (a + r * e).im ?_).trans (add_le_add (pow_le_pow_left₀ hs
          (le_sin_pi_segment ha hb hsa hsb hr) 2) le_rfl)
        rw [show (a + r * e).im = (1 - r) • a.im + r • (a + e).im by simp; ring]
        exact convex_uIcc _ _ left_mem_uIcc right_mem_uIcc (sub_nonneg.2 hr.2) hr.1
          (sub_add_cancel 1 r)
      rw [norm_mul, norm_mul, mul_assoc, ← sq, norm_div, norm_neg, norm_pow, norm_pow, norm_real,
        Real.norm_eq_abs, sq_abs, hC]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg _) hq hle)
        (sq_nonneg _)
  have h0 := norm_le_of_norm_deriv_le
    (g := fun r : ℝ => logTerm (a + r * e) - logTerm a - logTermDeriv a * (r * e))
    (p := fun r => C * r ^ 2 / 2) (fun r hr => ?_) (by simp) (fun r => ?_) (by simp) h1 1
      (by simp)
  · simp only [ofReal_one, one_mul, one_pow, mul_one] at h0
    refine h0.trans_eq ?_
    rw [hC]
    field_simp
  · refine (((hasDerivAt_comp_add_mul (hasDerivAt_logTerm (hmem r hr).1 (hmem r hr).2)).sub_const
      _).sub ((((hasDerivAt_id (r : ℂ)).comp_ofReal).mul_const e).const_mul _)).congr_deriv ?_
    ring
  · refine ((((hasDerivAt_id r).pow 2).const_mul C).div_const 2).congr_deriv ?_
    simp
    ring

/-- The dilogarithm to fourth order, from a bound `α + β r` of the third derivative of
the logarithm on the segment. -/
theorem norm_dilog_taylor_of_bound (ha : a.re ∈ Ioo (0 : ℝ) 1) (hb : (a + e).re ∈ Ioo (0 : ℝ) 1)
    {α β : ℝ} (hK : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖cos (π * (a + r * e)) / sin (π * (a + r * e)) ^ 3‖ ≤ α + β * r) :
    ‖dilog (a + e) - (dilog a - logTerm a * e - logTermDeriv a * e ^ 2 / 2 +
        (π : ℂ) ^ 2 / (6 * sin (π * a) ^ 2) * e ^ 3)‖ ≤
      π ^ 3 / 12 * (α + β / 5) * ‖e‖ ^ 4 := by
  set C := 2 * π ^ 3 * ‖e‖ ^ 4 with hC
  set σ := sin (π * a)
  have hmem := fun r (hr : r ∈ Icc (0 : ℝ) 1) => re_add_mul_mem ha hb hr
  have hbound : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖-(2 * (π : ℂ) ^ 3 * cos (π * (a + r * e)) / sin (π * (a + r * e)) ^ 3) * e * e * e * e‖ ≤
        C * (α + β * r) := fun r hr => by
    rw [mul_div_assoc]
    simp only [norm_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
      Complex.norm_two]
    calc 2 * π ^ 3 * ‖cos (π * (a + r * e)) / sin (π * (a + r * e)) ^ 3‖ * ‖e‖ * ‖e‖ * ‖e‖ * ‖e‖
        = 2 * π ^ 3 * ‖cos (π * (a + r * e)) / sin (π * (a + r * e)) ^ 3‖ * ‖e‖ ^ 4 := by ring
      _ ≤ 2 * π ^ 3 * (α + β * r) * ‖e‖ ^ 4 := by
          gcongr
          exact hK r hr
      _ = _ := by rw [hC]; ring
  have h3 : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖-(-(π : ℂ) ^ 2 / sin (π * (a + r * e)) ^ 2 + (π : ℂ) ^ 2 / σ ^ 2) * e * e * e‖ ≤
        C * (α * r + β * r ^ 2 / 2) := by
    refine norm_le_of_norm_deriv_le (fun r hr => ?_) (by simp [σ, neg_div]) (fun r => ?_) (by simp)
      hbound
    · refine (((((hasDerivAt_comp_add_mul (hasDerivAt_neg_pi_sq_div_sin_sq (hmem r hr).1
        (hmem r hr).2)).add_const _).neg).mul_const e).mul_const e).mul_const e |>.congr_deriv ?_
      ring
    · refine ((((hasDerivAt_id r).const_mul α).add
        ((((hasDerivAt_id r).pow 2).const_mul β).div_const 2)).const_mul C).congr_deriv ?_
      norm_num
      left; ring
  have h2 : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖-(logTermDeriv (a + r * e) - logTermDeriv a + (π : ℂ) ^ 2 / σ ^ 2 * (r * e)) * e * e‖ ≤
        C * (α * r ^ 2 / 2 + β * r ^ 3 / 6) := by
    refine norm_le_of_norm_deriv_le (fun r hr => ?_) (by simp) (fun r => ?_) (by simp) h3
    · refine (((((hasDerivAt_comp_add_mul (hasDerivAt_logTermDeriv (hmem r hr).1
        (hmem r hr).2)).sub_const _).add ((((hasDerivAt_id (r : ℂ)).comp_ofReal).mul_const
          e).const_mul _)).neg).mul_const e).mul_const e |>.congr_deriv ?_
      ring
    · refine ((((((hasDerivAt_id r).pow 2).const_mul α).div_const 2).add
        ((((hasDerivAt_id r).pow 3).const_mul β).div_const 6)).const_mul C).congr_deriv ?_
      norm_num
      left; ring
  have h1 : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖-(logTerm (a + r * e) - logTerm a - logTermDeriv a * (r * e) +
          (π : ℂ) ^ 2 / (2 * σ ^ 2) * (r * e) ^ 2) * e‖ ≤
        C * (α * r ^ 3 / 6 + β * r ^ 4 / 24) := by
    refine norm_le_of_norm_deriv_le (fun r hr => ?_) (by simp) (fun r => ?_) (by simp) h2
    · have hl := ((hasDerivAt_id (r : ℂ)).comp_ofReal).mul_const e
      refine (((((hasDerivAt_comp_add_mul (hasDerivAt_logTerm (hmem r hr).1
        (hmem r hr).2)).sub_const _).sub (hl.const_mul _)).add
          ((hl.pow 2).const_mul _)).neg).mul_const e |>.congr_deriv ?_
      simp only [id]
      push_cast
      ring
    · refine ((((((hasDerivAt_id r).pow 3).const_mul α).div_const 6).add
        ((((hasDerivAt_id r).pow 4).const_mul β).div_const 24)).const_mul C).congr_deriv ?_
      norm_num
      left; ring
  have h0 := norm_le_of_norm_deriv_le
    (g := fun r : ℝ => dilog (a + r * e) - (dilog a - logTerm a * (r * e) -
      logTermDeriv a * (r * e) ^ 2 / 2 + (π : ℂ) ^ 2 / (6 * σ ^ 2) * (r * e) ^ 3))
    (p := fun r => C * (α * r ^ 4 / 24 + β * r ^ 5 / 120))
    (fun r hr => ?_) (by simp) (fun r => ?_) (by simp) h1 1 (by simp)
  · simp only [ofReal_one, one_mul, one_pow] at h0
    refine h0.trans_eq ?_
    rw [hC]
    ring
  · have hl := ((hasDerivAt_id (r : ℂ)).comp_ofReal).mul_const e
    refine ((hasDerivAt_comp_add_mul (hasDerivAt_dilog (hmem r hr).1 (hmem r hr).2)).sub
      ((((hl.const_mul _).const_sub _).sub (((hl.pow 2).const_mul _).div_const 2)).add
        ((hl.pow 3).const_mul _))).congr_deriv ?_
    simp
    ring
  · refine ((((((hasDerivAt_id r).pow 4).const_mul α).div_const 24).add
        ((((hasDerivAt_id r).pow 5).const_mul β).div_const 120)).const_mul C).congr_deriv ?_
    norm_num
    left; ring

/-- **The dilogarithm to fourth order.** -/
theorem norm_dilog_taylor_le (ha : a.re ∈ Ioo (0 : ℝ) 1) (hb : (a + e).re ∈ Ioo (0 : ℝ) 1)
    {s₀ s₁ : ℝ} (hs₀ : 0 < s₀) (hs₁ : 0 < s₁) (hsa : s₀ ≤ Real.sin (π * a.re))
    (hsb : s₁ ≤ Real.sin (π * (a + e).re)) :
    ‖dilog (a + e) - (dilog a - logTerm a * e - logTermDeriv a * e ^ 2 / 2 +
        (π : ℂ) ^ 2 / (6 * sin (π * a) ^ 2) * e ^ 3)‖ ≤
      π ^ 3 / 12 * (4 / (5 * s₀ ^ 3) + 1 / (5 * s₁ ^ 3)) * ‖e‖ ^ 4 := by
  refine (norm_dilog_taylor_of_bound ha hb (α := 1 / s₀ ^ 3) (β := 1 / s₁ ^ 3 - 1 / s₀ ^ 3)
    fun r hr => ?_).trans_eq (by ring)
  have hw : (1 - r) * s₀ + r * s₁ ≤ Real.sin (π * (a + r * e).re) :=
    (add_le_add (mul_le_mul_of_nonneg_left hsa (sub_nonneg.2 hr.2))
      (mul_le_mul_of_nonneg_left hsb hr.1)).trans (le_sin_pi_re_add_mul ha hb hr)
  have hw0 : 0 < (1 - r) * s₀ + r * s₁ := by
    have := convex_Ioi (0 : ℝ) hs₀ hs₁ (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    simpa using this
  have hconv := (convexOn_zpow (𝕜 := ℝ) (-3)).2 hs₀ hs₁ (sub_nonneg.2 hr.2) hr.1
    (sub_add_cancel 1 r)
  simp only [smul_eq_mul, show (-3 : ℤ) = -((3 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
    inv_eq_one_div] at hconv
  exact (norm_cos_div_sin_pow_three_le hw0 hw).trans (hconv.trans_eq (by ring))

/-- **The dilogarithm to fourth order away from the real axis**, the sine of the real part being at
least `s` at both ends and `|sinh (π Im t)|` at least `h` on the segment. -/
theorem norm_dilog_taylor_le_of_height (ha : a.re ∈ Ioo (0 : ℝ) 1)
    (hb : (a + e).re ∈ Ioo (0 : ℝ) 1) {s h : ℝ} (hs : 0 < s) (hsa : s ≤ Real.sin (π * a.re))
    (hsb : s ≤ Real.sin (π * (a + e).re)) (hh : 0 ≤ h)
    (hhu : ∀ u ∈ uIcc a.im (a + e).im, h ≤ |Real.sinh (π * u)|) :
    ‖dilog (a + e) - (dilog a - logTerm a * e - logTermDeriv a * e ^ 2 / 2 +
        (π : ℂ) ^ 2 / (6 * sin (π * a) ^ 2) * e ^ 3)‖ ≤
      π ^ 3 / 12 * (Real.sqrt (1 + h ^ 2) / Real.sqrt (s ^ 2 + h ^ 2) ^ 3) * ‖e‖ ^ 4 := by
  refine (norm_dilog_taylor_of_bound ha hb
    (α := Real.sqrt (1 + h ^ 2) / Real.sqrt (s ^ 2 + h ^ 2) ^ 3) (β := 0)
    fun r hr => ?_).trans_eq (by ring)
  rw [zero_mul, add_zero]
  refine norm_cos_div_sin_pow_three_le_of_height hs (le_sin_pi_segment ha hb hsa hsb hr) hh
    (hhu _ ?_)
  rw [show (a + r * e).im = (1 - r) • a.im + r • (a + e).im by simp; ring]
  exact convex_uIcc _ _ left_mem_uIcc right_mem_uIcc (sub_nonneg.2 hr.2) hr.1
    (sub_add_cancel 1 r)

end Segment

end VolumeConjecture.Expansion

end
