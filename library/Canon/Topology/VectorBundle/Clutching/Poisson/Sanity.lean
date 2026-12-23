import Canon.Topology.VectorBundle.Clutching.Poisson

open Complex Real Metric

/-- Hatcher's closed form holds: `P(r, φ) = (1/2π) (1 - r²) / (1 - 2r cos φ + r²)` for all real
`r, φ`.
Catalogue: ht-def-poisson-kernel. -/
theorem unitDiscPoissonKernel_eq_div (r φ : ℝ) :
    unitDiscPoissonKernel r φ =
      (2 * π)⁻¹ * ((1 - r ^ 2) / (1 - 2 * r * Real.cos φ + r ^ 2)) := by
  have hden : ‖exp (φ * I) - (r : ℂ)‖ ^ 2 = 1 - 2 * r * Real.cos φ + r ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]
    simp only [sub_re, sub_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, ofReal_re, ofReal_im,
      sub_zero]
    nlinarith [Real.sin_sq_add_cos_sq φ]
  rw [unitDiscPoissonKernel_eq_poissonKernel, poissonKernel_def]
  simp only [sub_zero, norm_exp_ofReal_mul_I, norm_real, Real.norm_eq_abs, sq_abs, one_pow, hden]

/-- At radius zero the Poisson kernel is the constant `1/2π`, so the Abel mean at `r = 0` is the
mean value `a₀`.
Catalogue: ht-def-poisson-kernel. -/
theorem unitDiscPoissonKernel_zero_radius (φ : ℝ) :
    unitDiscPoissonKernel 0 φ = (2 * π)⁻¹ := by
  rw [unitDiscPoissonKernel_eq_div]
  norm_num

/-- On the source's range `0 ≤ r < 1` the Poisson kernel is strictly positive.
Catalogue: ht-def-poisson-kernel. -/
theorem unitDiscPoissonKernel_pos {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (φ : ℝ) :
    0 < unitDiscPoissonKernel r φ := by
  rw [unitDiscPoissonKernel_eq_div]
  have hnum : 0 < 1 - r ^ 2 := by nlinarith
  have hden : 0 < 1 - 2 * r * Real.cos φ + r ^ 2 := by
    nlinarith [Real.cos_le_one φ, mul_nonneg hr₀ (sub_nonneg.2 (Real.cos_le_one φ))]
  have hπ : 0 < (2 * π)⁻¹ := by positivity
  exact mul_pos hπ (div_pos hnum hden)

/-- Hatcher's fact (b) in the proof of Lemma 2.5: `∫₀^{2π} P(r, φ) dφ = 1` for
`0 ≤ r < 1`.
Catalogue: ht-def-poisson-kernel. -/
theorem unitDiscPoissonKernel_integral_eq_one {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) :
    ∫ φ in (0 : ℝ)..2 * π, unitDiscPoissonKernel r φ = 1 := by
  have hw : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_eq_abs, abs_of_nonneg hr₀]
    exact hr₁
  have hf : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball 0 1) := diffContOnCl_const
  have key := hf.circleAverage_poissonKernel_smul (c := 0) hw
  rw [circleAverage_def] at key
  simp only [Pi.smul_apply', circleMap_zero, ofReal_one, one_mul, real_smul, mul_one] at key
  rw [intervalIntegral.integral_ofReal, ← ofReal_mul, ofReal_eq_one] at key
  simp only [unitDiscPoissonKernel_eq_poissonKernel]
  rw [intervalIntegral.integral_const_mul]
  simpa [smul_eq_mul] using key
