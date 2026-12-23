import Canon.Lemmas.Dilogarithm.Deriv
import Canon.Lemmas.StateIntegral.Volume
import Canon.Published3.VolumeConjecture.SumPotential

/-!
# Tests for the potential function of a q-hypergeometric sum

The potential function of the product `(q)_n` alone is the integral of `log (1 - exp (2πi s))`, the
growth rate of this product. The Kashaev sum of the figure-eight knot has the terms `(q)_n (q⁻¹)_n`;
its potential function has the critical point `5 / 6`, where the real part is the volume of the knot
complement divided by `2π`.
-/

namespace Published3.SumPotential.Sanity

open Complex

/-- Value: a sum whose terms are the powers `q ^ (n ^ 2)`, so that `Q(t) = t ^ 2` and there are no
products, has the potential function `2πi t ^ 2`, which is `2πi` at `1`. -/
theorem sumPotential_gauss : sumPotential (Empty.elim : Empty → ℤ) (fun _ _ => 0)
    (fun t => t () ^ 2) (fun _ : Unit => 1) = 2 * Real.pi * I := by
  simp [sumPotential]

/-- The value of the dilogarithm at `1`. -/
theorem dilog_one_eq : dilog 1 = (Real.pi : ℂ) ^ 2 / 6 := by
  have h : exp ((0 : ℝ) * I) = 1 := by simp
  rw [← h]
  refine Complex.ext ?_ ?_
  · rw [dilog_exp_mul_I_re le_rfl (by positivity)]
    norm_cast
    ring
  · rw [dilog_exp_mul_I_im, zero_div, Hyperbolic.lobachevsky_zero]
    norm_cast

/-- Value: the potential function of the product `(q)_n` alone vanishes at `0`. -/
theorem sumPotential_single_zero :
    sumPotential (fun _ : Unit => 1) (fun _ t => t ()) (fun _ => 0) (fun _ : Unit => 0) = 0 := by
  simp [sumPotential, dilog_one_eq]

/-- Property: the potential function of the product `(q)_n ^ k` with the factor `exp (2πi N Q(t))`
has the derivative `2πi Q' + k log (1 - exp (2πi s))`, so that it is the growth rate of this term.
-/
theorem hasDerivAt_sumPotential {k : ℤ} {Q : ℂ → ℂ} {Q' s : ℂ} (hQ : HasDerivAt Q Q' s)
    (hs : 1 - exp (2 * Real.pi * I * s) ∈ slitPlane) :
    HasDerivAt (fun u => sumPotential (fun _ : Unit => k) (fun _ t => t ()) (fun t => Q (t ()))
      (fun _ : Unit => u)) (2 * Real.pi * I * Q' + k * log (1 - exp (2 * Real.pi * I * s))) s := by
  have h0 : (2 * Real.pi * I : ℂ) ≠ 0 := two_pi_I_ne_zero
  have h1 : HasDerivAt (fun u => exp (2 * Real.pi * I * u))
      (exp (2 * Real.pi * I * s) * (2 * Real.pi * I)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * Real.pi * I)).cexp
  have h2 := (hasDerivAt_dilog_of_one_sub_mem_slitPlane (exp_ne_zero _) hs).comp s h1
  simp only [sumPotential, Finset.univ_unique, Finset.sum_singleton]
  refine ((hQ.const_mul (2 * Real.pi * I)).add
    (((h2.const_sub (Real.pi ^ 2 / 6 : ℂ)).const_mul (k : ℂ)).div_const
      (2 * Real.pi * I))).congr_deriv ?_
  have h3 := exp_ne_zero (2 * Real.pi * I * s)
  field_simp

/-- The dilogarithm argument of the figure-eight knot. -/
theorem one_sub_exp_five_sixths :
    1 - exp (2 * Real.pi * I * (5 / 6)) = exp ((Real.pi / 3 : ℝ) * I) := by
  have h1 : (2 * Real.pi * I * (5 / 6) : ℂ) = ((-(Real.pi / 3) : ℝ) : ℂ) * I + 2 * Real.pi * I := by
    push_cast
    ring
  rw [h1, exp_periodic, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three]
  push_cast
  ring

/-- Example: the terms of the Kashaev sum of the figure-eight knot are `(q)_n (q⁻¹)_n`, which is
`(q)_n ^ 2` times `(-1) ^ n q ^ (-n (n + 1) / 2)`. Their potential function has the critical point
`5 / 6`. -/
theorem hasDerivAt_figureEight :
    HasDerivAt (fun u => sumPotential (fun _ : Unit => 2) (fun _ t => t ())
      (fun t => (t () - t () ^ 2) / 2) (fun _ : Unit => u)) 0 (5 / 6) := by
  have h1 := one_sub_exp_five_sixths
  have h2 : HasDerivAt (fun u : ℂ => (u - u ^ 2) / 2) (-1 / 3) (5 / 6) :=
    (((hasDerivAt_id (5 / 6 : ℂ)).sub ((hasDerivAt_id (5 / 6 : ℂ)).pow 2)).div_const 2).congr_deriv
      (by norm_num)
  have h3 : exp ((Real.pi / 3 : ℝ) * I) ∈ slitPlane := by
    refine Or.inl ?_
    rw [exp_ofReal_mul_I_re, Real.cos_pi_div_three]
    norm_num
  refine (hasDerivAt_sumPotential h2 (h1 ▸ h3)).congr_deriv ?_
  have h4 : log (exp ((Real.pi / 3 : ℝ) * I)) = (Real.pi / 3 : ℝ) * I := by
    have h5 : ((Real.pi / 3 : ℝ) * I).im = Real.pi / 3 := by simp
    exact log_exp (by rw [h5]; linarith [Real.pi_pos]) (by rw [h5]; linarith [Real.pi_pos])
  rw [h1, h4]
  push_cast
  ring

/-- Value: at this critical point the potential function is `6 Λ(π/3) / (2π)`, where `Λ` is
Lobachevsky's function and `6 Λ(π/3)` is the volume of the complement of the figure-eight knot. -/
theorem figureEight_value :
    sumPotential (fun _ : Unit => 2) (fun _ t => t ()) (fun t => (t () - t () ^ 2) / 2)
      (fun _ : Unit => 5 / 6) =
        (6 * Hyperbolic.lobachevsky (Real.pi / 3) / (2 * Real.pi) : ℝ) := by
  have hπ := Real.pi_pos
  have h1 : (2 * Real.pi * I * (5 / 6) : ℂ) = ((5 * Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast
    ring
  have h2 : Hyperbolic.lobachevsky (5 * Real.pi / 3 / 2) =
      -(3 / 2 * Hyperbolic.lobachevsky (Real.pi / 3)) := by
    rw [show 5 * Real.pi / 3 / 2 = -(Real.pi / 6) + Real.pi by ring, Hyperbolic.lobachevsky_add_pi,
      Hyperbolic.lobachevsky_neg, Hyperbolic.lobachevsky_pi_div_six]
  have h3 : dilog (exp ((5 * Real.pi / 3 : ℝ) * I)) = ((Real.pi ^ 2 / 36 : ℝ) : ℂ) -
      ((3 * Hyperbolic.lobachevsky (Real.pi / 3) : ℝ) : ℂ) * I := by
    refine Complex.ext ?_ ?_
    · rw [dilog_exp_mul_I_re (by positivity) (by linarith)]
      simp only [sub_re, ofReal_re, mul_re, I_re, ofReal_im, I_im]
      ring
    · rw [dilog_exp_mul_I_im, h2]
      simp only [sub_im, ofReal_re, mul_im, I_re, ofReal_im, I_im]
      ring
  have h4 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  simp only [sumPotential, Finset.univ_unique, Finset.sum_singleton]
  rw [h1, h3]
  push_cast
  field_simp
  linear_combination 360 * (Real.pi : ℂ) ^ 2 * I_sq

/-- Non-example: the point `1 / 2` is not critical for this potential function. -/
theorem not_hasDerivAt_figureEight_half :
    ¬ HasDerivAt (fun u => sumPotential (fun _ : Unit => 2) (fun _ t => t ())
      (fun t => (t () - t () ^ 2) / 2) (fun _ : Unit => u)) 0 (1 / 2) := by
  intro h
  have h1 : 1 - exp (2 * Real.pi * I * (1 / 2)) = ((2 : ℝ) : ℂ) := by
    rw [show (2 * Real.pi * I * (1 / 2) : ℂ) = Real.pi * I by ring, exp_pi_mul_I]
    norm_num
  have h2 : HasDerivAt (fun u : ℂ => (u - u ^ 2) / 2) 0 (1 / 2) :=
    (((hasDerivAt_id (1 / 2 : ℂ)).sub ((hasDerivAt_id (1 / 2 : ℂ)).pow 2)).div_const 2).congr_deriv
      (by norm_num)
  have h3 := h.unique (hasDerivAt_sumPotential h2
    (h1 ▸ ofReal_mem_slitPlane.2 two_pos))
  rw [h1, ← ofReal_log two_pos.le, mul_zero, zero_add] at h3
  have h4 := Real.log_pos one_lt_two
  have h5 : ((2 : ℤ) : ℂ) * (Real.log 2 : ℝ) = ((2 * Real.log 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h5] at h3
  exact absurd (ofReal_eq_zero.1 h3.symm) (by positivity)

end Published3.SumPotential.Sanity
