import Canon.Other.Proofs.Lemmas.Skein.StatedSpanning.TrivialTurning

/-!
# The turning of an embedded arc in a strip

The velocity of a smooth embedded arc in the strip `0 ≤ im z ≤ 1` has a smooth logarithm whose
angles at both ends lie in `(-π, π)` when the arc crosses the strip upwards, or runs from a point of
the upper line to one further right: such an arc turns as often as a straight or a U-shaped one.

## Main results

* `Canon.exists_log_velocity_of_arc_across`
* `Canon.exists_log_velocity_of_arc_below`
-/

noncomputable section

open Set Real Complex
open scoped ContDiff ComplexConjugate

namespace Canon

variable {z : ℝ → ℂ}

/-- An arc that crosses the strip upwards leaves and arrives upwards, and turns by less than a half
turn between. -/
theorem exists_log_velocity_of_arc_across (hz : ContDiffOn ℝ ∞ z (Icc 0 1))
    (hinj : InjOn z (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin z (Icc 0 1) t ≠ 0)
    (him : ∀ t ∈ Icc (0 : ℝ) 1, (z t).im ∈ Icc (0 : ℝ) 1) (h0 : (z 0).im = 0) (h1 : (z 1).im = 1)
    (d0 : 0 < (derivWithin z (Icc 0 1) 0).im) (d1 : 0 < (derivWithin z (Icc 0 1) 1).im) :
    ∃ L : ℝ → ℂ, ContDiffOn ℝ ∞ L (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = derivWithin z (Icc 0 1) t) ∧
      (L 0).im ∈ Ioo (-π) π ∧ (L 1).im ∈ Ioo (-π) π := by
  have hπ := pi_pos
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set ζ : ℝ → ℂ := fun t => exp (π * z t) with hζdef
  have hzd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ζ
      (exp (π * z t) * (π * derivWithin z (Icc 0 1) t)) (Icc 0 1) t := fun t ht =>
    (((hz.differentiableOn (by simp) t ht).hasDerivWithinAt).const_mul (π : ℂ)).cexp
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin ζ (Icc 0 1) t =
      exp (π * z t) * (π * derivWithin z (Icc 0 1) t) := fun t ht =>
    (hzd t ht).derivWithin (hU t ht)
  have hζ : ContDiffOn ℝ ∞ ζ (Icc 0 1) :=
    ((Complex.contDiff_exp (𝕜 := ℂ)).restrict_scalars ℝ).comp_contDiffOn
      (contDiffOn_const.mul hz)
  have hrange : ∀ t ∈ Icc (0 : ℝ) 1, -π < ((π : ℂ) * z t).im ∧ ((π : ℂ) * z t).im ≤ π :=
    fun t ht => by
      obtain ⟨ha, hb⟩ := him t ht
      simp only [im_ofReal_mul]
      constructor <;> nlinarith
  have hinjζ : InjOn ζ (Icc 0 1) := fun s hs t ht he => hinj hs ht (by
    have := congrArg Complex.log he
    rw [log_exp (hrange s hs).1 (hrange s hs).2, log_exp (hrange t ht).1 (hrange t ht).2] at this
    exact mul_left_cancel₀ (ofReal_ne_zero.2 hπ.ne') this)
  have hre0 : ((π : ℂ) * z 0).im = 0 := by simp [h0]
  have hre1 : ((π : ℂ) * z 1).im = π := by simp [h1]
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨L, hL, hLe, hL0, -, hL1⟩ := exists_log_velocity_of_arc_above hζ hinjζ
    (fun t ht => by
      rw [hd t ht]
      exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (ofReal_ne_zero.2 hπ.ne') (hne t ht)))
    (fun t ht => by
      rw [hζdef, exp_im]
      obtain ⟨ha, hb⟩ := him t ht
      refine mul_nonneg (Real.exp_nonneg _) (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_) <;>
        simp only [im_ofReal_mul] <;> nlinarith)
    (by simp [hζdef, exp_im, h0]) (by simp [hζdef, exp_im, h1])
    (by
      rw [hd 0 hm0]
      simp only [mul_im, exp_re, exp_im, hre0, Real.cos_zero, Real.sin_zero]
      simp only [ofReal_re, ofReal_im, mul_one, mul_zero, zero_mul, add_zero]
      exact mul_pos (Real.exp_pos _) (mul_pos hπ d0))
    (by
      rw [hd 1 hm1]
      simp only [mul_im, exp_re, exp_im, hre1, Real.cos_pi, Real.sin_pi]
      simp only [ofReal_re, ofReal_im, mul_zero, zero_mul, add_zero]
      nlinarith [mul_pos (Real.exp_pos ((π : ℂ) * z 1).re) (mul_pos hπ d1)])
  have hlt : (ζ 1).re < (ζ 0).re := by
    simp only [hζdef, exp_re, hre0, hre1, Real.cos_zero, Real.cos_pi]
    linarith [Real.exp_pos ((π : ℂ) * z 1).re, Real.exp_pos ((π : ℂ) * z 0).re]
  have hL1' := hL1 hlt
  refine ⟨fun t => L t - (π * z t + Real.log π),
    hL.sub ((contDiffOn_const.mul hz).add contDiffOn_const), fun t ht => ?_, ?_, ?_⟩
  · have hlog : exp ((Real.log π : ℝ) : ℂ) = π := by
      rw [← ofReal_exp, Real.exp_log hπ]
    rw [Complex.exp_sub, hLe t ht, hd t ht, Complex.exp_add, hlog]
    have h := exp_ne_zero ((π : ℂ) * z t)
    have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
    field_simp
  · simp only [sub_im, add_im, hre0, ofReal_im, add_zero, sub_zero]
    exact ⟨by linarith [hL0.1], hL0.2⟩
  · simp only [sub_im, add_im, hre1, ofReal_im, add_zero]
    exact ⟨by linarith [hL1'.1], by linarith [hL1'.2]⟩

/-- An arc below the upper line that runs from one point of it to one further right turns as a
U. -/
theorem exists_log_velocity_of_arc_below (hz : ContDiffOn ℝ ∞ z (Icc 0 1))
    (hinj : InjOn z (Icc 0 1)) (hne : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin z (Icc 0 1) t ≠ 0)
    (him : ∀ t ∈ Icc (0 : ℝ) 1, (z t).im ≤ 1) (h0 : (z 0).im = 1) (h1 : (z 1).im = 1)
    (d0 : (derivWithin z (Icc 0 1) 0).im < 0) (d1 : 0 < (derivWithin z (Icc 0 1) 1).im)
    (hlt : (z 0).re < (z 1).re) :
    ∃ L : ℝ → ℂ, ContDiffOn ℝ ∞ L (Icc 0 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, exp (L t) = derivWithin z (Icc 0 1) t) ∧
      (L 0).im ∈ Ioo (-π) π ∧ (L 1).im ∈ Ioo (-π) π := by
  have hπ := pi_pos
  have hU : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set ζ : ℝ → ℂ := fun t => conj (z t) + I with hζdef
  have hd : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin ζ (Icc 0 1) t = conj (derivWithin z (Icc 0 1) t) :=
    fun t ht => ((conjCLE.hasFDerivAt.comp_hasDerivWithinAt t
      (hz.differentiableOn (by simp) t ht).hasDerivWithinAt).add_const I).derivWithin (hU t ht)
  have hζ : ContDiffOn ℝ ∞ ζ (Icc 0 1) :=
    (conjCLE.contDiff.comp_contDiffOn hz).add contDiffOn_const
  have hm0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hm1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  obtain ⟨L, hL, hLe, hL0, hL1, -⟩ := exists_log_velocity_of_arc_above hζ
    (fun s hs t ht he => hinj hs ht ((starRingEnd ℂ).injective (add_right_cancel he)))
    (fun t ht => by rw [hd t ht]; simpa using hne t ht)
    (fun t ht => by simp [hζdef, him t ht]) (by simp [hζdef, h0]) (by simp [hζdef, h1])
    (by rw [hd 0 hm0]; simpa using d0) (by rw [hd 1 hm1]; simpa using d1)
  have h1' := hL1 (by simpa [hζdef] using hlt)
  refine ⟨fun t => conj (L t), conjCLE.contDiff.comp_contDiffOn hL, fun t ht => ?_, ?_, ?_⟩
  · rw [exp_conj, hLe t ht, hd t ht, Complex.conj_conj]
  · simp only [conj_im]
    exact ⟨by linarith [hL0.2], by linarith [hL0.1]⟩
  · simp only [conj_im]
    exact ⟨by linarith [h1'.2], by linarith [h1'.1]⟩

end Canon
