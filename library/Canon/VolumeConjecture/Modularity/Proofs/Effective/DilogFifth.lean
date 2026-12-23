/-
The dilogarithm to fifth order on a segment of the strip.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Effective.DilogTaylor

/-!
# The remainder of fifth order of the dilogarithm

The fifth derivative of the dilogarithm is `2π⁴ (1 + 2 cos² (π t)) / sin⁴ (π t)`, whose modulus
decreases in the sine of the real part and in the hyperbolic sine of the imaginary part.  A bound
of it on each of `N` equal steps of a segment gives one of the remainder after the fourth power,
by the mean value inequality for the expansion at the moving point.

## Main results

* `VolumeConjecture.Expansion.norm_one_add_two_cos_sq_div_sin_pow_four_le`: the modulus.
* `VolumeConjecture.Expansion.norm_dilog_taylor_four_le`: the remainder.
-/

noncomputable section

open Complex Set Canon Canon.QuantumDilog
open Canon.FiveTwo (logTerm logTermDeriv hasDerivAt_dilog hasDerivAt_logTerm)
open scoped Real

namespace VolumeConjecture.Expansion

/-- The modulus of the cosine squared. -/
theorem norm_cos_pi_mul_sq (t : ℂ) :
    ‖cos (π * t)‖ ^ 2 = Real.cos (π * t.re) ^ 2 + Real.sinh (π * t.im) ^ 2 := by
  conv_lhs => rw [show (π : ℂ) * t = (π * t.re : ℝ) + (π * t.im : ℝ) * I by
    apply Complex.ext <;> simp]
  rw [Complex.sq_norm, cos_add_mul_I, ← ofReal_sin, ← ofReal_cosh, ← ofReal_cos, ← ofReal_sinh,
    sub_eq_add_neg, ← ofReal_mul, ← neg_mul, ← ofReal_mul, ← ofReal_neg, normSq_add_mul_I,
    neg_sq, mul_pow, mul_pow, Real.cosh_sq]
  linear_combination (Real.sinh (π * t.im) ^ 2) * Real.sin_sq_add_cos_sq (π * t.re)

/-- A bound of the fifth derivative of the dilogarithm. -/
theorem norm_one_add_two_cos_sq_div_sin_pow_four_le {t : ℂ} {s h : ℝ} (hs : 0 < s)
    (hst : s ≤ Real.sin (π * t.re)) (hh : 0 ≤ h) (hht : h ≤ |Real.sinh (π * t.im)|) :
    ‖(1 + 2 * cos (π * t) ^ 2) / sin (π * t) ^ 4‖ ≤
      (3 - 2 * s ^ 2 + 2 * h ^ 2) / (s ^ 2 + h ^ 2) ^ 2 := by
  set σ := Real.sin (π * t.re) ^ 2
  set η := Real.sinh (π * t.im) ^ 2
  have ha : s ^ 2 ≤ σ := pow_le_pow_left₀ hs.le hst 2
  have hb : h ^ 2 ≤ η := (pow_le_pow_left₀ hh hht 2).trans_eq (sq_abs _)
  have h1 : σ ≤ 1 := Real.sin_sq_le_one _
  have hs2 : 0 < s ^ 2 := pow_pos hs 2
  set a₀ := s ^ 2
  set b₀ := h ^ 2
  have hb0 : 0 ≤ b₀ := sq_nonneg h
  have hnum : ‖1 + 2 * cos (π * t) ^ 2‖ ≤ 3 - 2 * σ + 2 * η := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_one, norm_mul, norm_pow, norm_cos_pi_mul_sq, Complex.norm_two]
    linear_combination 2 * Real.sin_sq_add_cos_sq (π * t.re)
  rw [norm_div, norm_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, norm_sin_pi_mul_sq]
  refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans ?_
  calc (3 - 2 * σ + 2 * η) / (σ + η) ^ 2 ≤ (3 - 2 * a₀ + 2 * η) / (a₀ + η) ^ 2 :=
        div_le_div₀ (by linarith) (by linarith) (by positivity)
          (pow_le_pow_left₀ (by linarith) (by linarith) 2)
    _ ≤ (3 - 2 * a₀ + 2 * b₀) / (a₀ + b₀) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have e : 0 ≤ (η - b₀) * ((3 - 2 * a₀) * (2 * a₀ + η + b₀) + 2 * (η * b₀ - a₀ ^ 2)) := by
          refine mul_nonneg (by linarith) ?_
          nlinarith [mul_nonneg (hs2.le) (sub_nonneg.2 (ha.trans h1)), mul_nonneg
            (show 0 ≤ 3 - 2 * a₀ by linarith) (show 0 ≤ η + b₀ by linarith),
            mul_nonneg (hb0.trans hb) hb0]
        nlinarith [e]

/-- The fourth derivative of the logarithm. -/
theorem hasDerivAt_cos_div_sin_pow_three {t : ℂ} (h0 : 0 < t.re) (h1 : t.re < 1) :
    HasDerivAt (fun u : ℂ => 2 * (π : ℂ) ^ 3 * cos (π * u) / sin (π * u) ^ 3)
      (-2 * (π : ℂ) ^ 4 * (1 + 2 * cos (π * t) ^ 2) / sin (π * t) ^ 4) t := by
  have hsin := sin_pi_mul_ne_zero h0 h1
  have hl : HasDerivAt (fun u : ℂ => (π : ℂ) * u) π t := by
    simpa using (hasDerivAt_id t).const_mul (π : ℂ)
  refine ((hl.ccos.const_mul (2 * (π : ℂ) ^ 3)).div (hl.csin.fun_pow 3)
    (pow_ne_zero _ hsin)).congr_deriv ?_
  have := sin_sq_add_cos_sq (π * t)
  field_simp
  linear_combination (-sin (π * t) ^ 2) * this

variable {a e : ℂ}

/-- The dilogarithm at `a + e` expanded to fourth order at `a + r e`. -/
def dilogTaylorAt (a e : ℂ) (r : ℝ) : ℂ :=
  let t := a + r * e
  let u := (1 - (r : ℂ)) * e
  dilog t - logTerm t * u - logTermDeriv t * u ^ 2 / 2 -
    -(π : ℂ) ^ 2 / sin (π * t) ^ 2 * u ^ 3 / 6 -
    2 * (π : ℂ) ^ 3 * cos (π * t) / sin (π * t) ^ 3 * u ^ 4 / 24

/-- The derivative of the expansion at the moving point. -/
theorem hasDerivAt_dilogTaylorAt {r : ℝ} (h : (a + r * e).re ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (dilogTaylorAt a e)
      ((π : ℂ) ^ 4 / 12 * (1 - (r : ℂ)) ^ 4 * e ^ 5 *
        ((1 + 2 * cos (π * (a + r * e)) ^ 2) / sin (π * (a + r * e)) ^ 4)) r := by
  obtain ⟨h0, h1⟩ := h
  have hu : HasDerivAt (fun v : ℝ => (1 - (v : ℂ)) * e) (-e) r := by
    simpa using ((hasDerivAt_id (r : ℂ)).comp_ofReal.const_sub 1).mul_const e
  refine (((((hasDerivAt_comp_add_mul (hasDerivAt_dilog h0 h1)).sub
    ((hasDerivAt_comp_add_mul (hasDerivAt_logTerm h0 h1)).mul hu)).sub
    (((hasDerivAt_comp_add_mul (hasDerivAt_logTermDeriv h0 h1)).mul (hu.fun_pow 2)).div_const 2)).sub
    (((hasDerivAt_comp_add_mul (hasDerivAt_neg_pi_sq_div_sin_sq h0 h1)).mul
      (hu.fun_pow 3)).div_const 6)).sub
    (((hasDerivAt_comp_add_mul (hasDerivAt_cos_div_sin_pow_three h0 h1)).mul
      (hu.fun_pow 4)).div_const 24)).congr_deriv ?_
  push_cast
  ring

/-- **The dilogarithm to fifth order**, from bounds `v` of the fifth derivative on the steps. -/
theorem norm_dilog_taylor_four_le (ha : a.re ∈ Ioo (0 : ℝ) 1) (hb : (a + e).re ∈ Ioo (0 : ℝ) 1)
    {N : ℕ} (hN : 0 < N) {v : Fin N → ℝ} (hv : ∀ i : Fin N,
      ∀ r ∈ Icc ((i : ℕ) / (N : ℝ)) (((i : ℕ) + 1) / N),
        ‖(1 + 2 * cos (π * (a + r * e)) ^ 2) / sin (π * (a + r * e)) ^ 4‖ ≤ v i) :
    ‖dilog (a + e) - (dilog a - logTerm a * e - logTermDeriv a * e ^ 2 / 2 +
        (π : ℂ) ^ 2 / (6 * sin (π * a) ^ 2) * e ^ 3 -
        (π : ℂ) ^ 3 * cos (π * a) / (12 * sin (π * a) ^ 3) * e ^ 4)‖ ≤
      π ^ 4 / 60 * (∑ i : Fin N, v i * ((1 - (i : ℕ) / (N : ℝ)) ^ 5 -
        (1 - ((i : ℕ) + 1) / N) ^ 5)) * ‖e‖ ^ 5 := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have e0 : dilogTaylorAt a e 0 = dilog a - logTerm a * e - logTermDeriv a * e ^ 2 / 2 +
      (π : ℂ) ^ 2 / (6 * sin (π * a) ^ 2) * e ^ 3 -
      (π : ℂ) ^ 3 * cos (π * a) / (12 * sin (π * a) ^ 3) * e ^ 4 := by
    simp [dilogTaylorAt]
    ring
  have e1 : dilogTaylorAt a e 1 = dilog (a + e) := by simp [dilogTaylorAt]
  have hsum := Finset.sum_range_sub (fun i : ℕ => dilogTaylorAt a e ((i : ℝ) / N)) N
  simp only [Nat.cast_zero, zero_div, div_self hN'.ne'] at hsum
  rw [← e0, ← e1, ← hsum, Finset.sum_range, Finset.mul_sum, Finset.sum_mul]
  refine norm_sum_le_of_le Finset.univ fun i _ => ?_
  set t₀ := ((i : ℕ) : ℝ) / N
  set t₁ := ((i : ℕ) + 1 : ℝ) / N
  have h01 : t₀ ≤ t₁ := div_le_div_of_nonneg_right (by linarith) hN'.le
  have h1 : t₁ ≤ 1 := by
    rw [div_le_one hN']
    exact_mod_cast i.isLt
  have hmem : ∀ r ∈ Icc t₀ t₁, r ∈ Icc (0 : ℝ) 1 := fun r hr =>
    ⟨(show (0 : ℝ) ≤ t₀ by positivity).trans hr.1, hr.2.trans h1⟩
  have hd := fun r (hr : r ∈ Icc t₀ t₁) =>
    hasDerivAt_dilogTaylorAt (re_add_mul_mem ha hb (hmem r hr))
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun r => dilogTaylorAt a e r - dilogTaylorAt a e t₀)
    (B := fun r => π ^ 4 / 60 * v i * ((1 - t₀) ^ 5 - (1 - r) ^ 5) * ‖e‖ ^ 5)
    (B' := fun r => π ^ 4 / 12 * v i * (1 - r) ^ 4 * ‖e‖ ^ 5)
    (fun r hr => ((hd r hr).sub_const _).continuousAt.continuousWithinAt)
    (fun r hr => ((hd r (Ico_subset_Icc_self hr)).sub_const _).hasDerivWithinAt)
    (by simp) (fun r => ?_) (fun r hr => ?_) (x := t₁) ⟨h01, le_rfl⟩
  · rw [Nat.cast_add, Nat.cast_one]
    exact h.trans_eq (by ring)
  · refine ((((((hasDerivAt_id r).const_sub 1).fun_pow 5).const_sub ((1 - t₀) ^ 5)).const_mul
      (π ^ 4 / 60 * v i)).mul_const (‖e‖ ^ 5)).congr_deriv ?_
    simp
    left
    ring
  · have hr' := hmem r (Ico_subset_Icc_self hr)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      show (π : ℂ) ^ 4 / 12 = ((π ^ 4 / 12 : ℝ) : ℂ) by push_cast; rfl,
      show (1 - (r : ℂ)) = ((1 - r : ℝ) : ℂ) by push_cast; rfl, norm_real, norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ π ^ 4 / 12),
      abs_of_nonneg (sub_nonneg.2 hr'.2)]
    calc π ^ 4 / 12 * (1 - r) ^ 4 * ‖e‖ ^ 5 * _ ≤ π ^ 4 / 12 * (1 - r) ^ 4 * ‖e‖ ^ 5 * v i :=
          mul_le_mul_of_nonneg_left (hv i r (Ico_subset_Icc_self hr)) (by positivity)
      _ = _ := by ring

end VolumeConjecture.Expansion

end
