import Canon.Lemmas.Hyperbolic.Lobachevsky
import Canon.Lemmas.Hyperbolic.Lobachevsky.Concavity
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.Potential
import Canon.WRT.FigureEightSurgeryAsymptotics.Proofs.Defs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The potential of the surgeries on the figure-eight knot over the strip

Over the strip `0 < Re α < π` the rate `lob` of a factor has derivative `-2 log (2 sin α)`, so its
real part is `height`, which is convex in the imaginary and strictly concave in the real part of
`α` over `[0, π/2]`.

## Main results

* `WRT.FigureEightAsymptotics.hasDerivAt_lob`, `WRT.FigureEightAsymptotics.hasDerivAt_lobDeriv`
* `WRT.FigureEightAsymptotics.re_lob`, `WRT.FigureEightAsymptotics.re_potential`
* `WRT.FigureEightAsymptotics.convexOn_height`,
  `WRT.FigureEightAsymptotics.strictConcaveOn_height`
-/

noncomputable section

open Complex Set MeasureTheory
open scoped Real

namespace WRT.FigureEightAsymptotics

variable {α β : ℂ} {x s t : ℝ} {p : ℤ}

/-- The real part of the sine. -/
theorem re_sin_add_mul_I (x u : ℝ) :
    (Complex.sin (x + u * I)).re = Real.sin x * Real.cosh u := by
  rw [Complex.sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh]
  simp only [add_re, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

/-- The imaginary part of the sine. -/
theorem im_sin_add_mul_I (x u : ℝ) :
    (Complex.sin (x + u * I)).im = Real.cos x * Real.sinh u := by
  rw [Complex.sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh]
  simp only [add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  ring

/-- The squared modulus of the sine. -/
theorem normSq_sin_add_mul_I (x u : ℝ) :
    normSq (Complex.sin (x + u * I)) = Real.sin x ^ 2 + Real.sinh u ^ 2 := by
  rw [normSq_apply, re_sin_add_mul_I, im_sin_add_mul_I]
  linear_combination Real.sin x ^ 2 * Real.cosh_sq u +
    Real.sinh u ^ 2 * Real.sin_sq_add_cos_sq x

/-- Over the open strip the sine has positive real part. -/
theorem re_sin_pos (h₀ : 0 < α.re) (h₁ : α.re < π) : 0 < (Complex.sin α).re := by
  rw [← re_add_im α, re_sin_add_mul_I]
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi h₀ h₁) (Real.cosh_pos _)

/-- Over the open strip twice the sine has positive real part. -/
theorem re_two_mul_sin_pos (h₀ : 0 < α.re) (h₁ : α.re < π) : 0 < (2 * Complex.sin α).re := by
  simpa using re_sin_pos h₀ h₁

/-- The logarithm of `1 - exp (2 i α)` over the strip. -/
theorem log_one_sub_exp (h₀ : 0 < α.re) (h₁ : α.re < π) :
    log (1 - cexp (2 * I * α)) = log (2 * Complex.sin α) + I * (α - π / 2) := by
  have hs := re_two_mul_sin_pos h₀ h₁
  have hne : 2 * Complex.sin α ≠ 0 := fun h => by simp [h] at hs
  have ha := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hs))
  have e : 1 - cexp (2 * I * α) = cexp (log (2 * Complex.sin α) + I * (α - π / 2)) := by
    rw [exp_add, exp_log hne, show I * (α - π / 2) = α * I - π / 2 * I by ring, exp_sub,
      exp_pi_div_two_mul_I, show 2 * I * α = α * I + α * I by ring, exp_add, Complex.sin, neg_mul,
      exp_neg]
    have := exp_ne_zero (α * I)
    have := I_ne_zero
    field_simp
  rw [e, log_exp]
  · simp [log_im]
    linarith [Real.pi_pos]
  · simp [log_im]
    linarith [Real.pi_pos]

/-- Over the strip the derivative of `lob` is `-2 log (2 sin α)`. -/
theorem lobDeriv_eq (h₀ : 0 < α.re) (h₁ : α.re < π) :
    lobDeriv α = -2 * log (2 * Complex.sin α) := by
  rw [lobDeriv, log_one_sub_exp h₀ h₁]
  ring

/-- The rate of a factor is holomorphic over the strip. -/
theorem hasDerivAt_lob (h₀ : 0 < α.re) (h₁ : α.re < π) : HasDerivAt lob (lobDeriv α) α := by
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have h2 : HasDerivAt (fun z : ℂ => Canon.QuantumDilog.dilog (z / π))
      (-Canon.FiveTwo.logTerm (α / π) * (1 / π)) α :=
    (Canon.FiveTwo.hasDerivAt_dilog
      (by rw [Complex.div_ofReal_re]; exact div_pos h₀ Real.pi_pos)
      (by rw [Complex.div_ofReal_re]; exact (div_lt_one Real.pi_pos).2 h₁)).comp
      (h := fun z : ℂ => z / π) α ((hasDerivAt_id α).div_const (π : ℂ))
  refine (((h2.sub_const _).const_mul (2 * (π : ℂ))).add
    ((((hasDerivAt_id α).sub_const ((π : ℂ) / 2)).pow 2).const_mul I)).congr_deriv ?_
  rw [lobDeriv, Canon.FiveTwo.logTerm,
    show 2 * (π : ℂ) * I * (α / π) = 2 * I * α by field_simp]
  simp
  field_simp

/-- The second derivative of `lob` is `-2 cot α`. -/
theorem hasDerivAt_lobDeriv (h₀ : 0 < α.re) (h₁ : α.re < π) :
    HasDerivAt lobDeriv (-2 * Complex.cot α) α := by
  have hs := re_two_mul_sin_pos h₀ h₁
  have hne : Complex.sin α ≠ 0 := fun h => by simp [h] at hs
  have h : HasDerivAt (fun z => -2 * log (2 * Complex.sin z)) (-2 * Complex.cot α) α := by
    refine ((((Complex.hasDerivAt_sin α).const_mul (2 : ℂ)).clog
      (mem_slitPlane_iff.2 (Or.inl hs))).const_mul (-2 : ℂ)).congr_deriv ?_
    rw [Complex.cot_eq_cos_div_sin]
    field_simp
  refine h.congr_of_eventuallyEq ?_
  have ho : IsOpen {z : ℂ | 0 < z.re ∧ z.re < π} :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const)
  filter_upwards [ho.mem_nhds ⟨h₀, h₁⟩] with z hz using lobDeriv_eq hz.1 hz.2

/-- The imaginary part of the derivative of `lob`. -/
theorem im_lobDeriv (h₀ : 0 < α.re) (h₁ : α.re < π) :
    (lobDeriv α).im = -2 * arg (Complex.sin α) := by
  rw [lobDeriv_eq h₀ h₁]
  have h2 : arg (2 * Complex.sin α) = arg (Complex.sin α) := by
    rw [← ofReal_ofNat, arg_real_mul _ two_pos]
  simp [log_im, h2]

/-- The derivative of `lob` along a vertical line. -/
theorem hasDerivAt_re_lob_vert (h₀ : 0 < x) (h₁ : x < π) (u : ℝ) :
    HasDerivAt (fun v : ℝ => (lob (x + v * I)).re) (2 * arg (Complex.sin (x + u * I))) u := by
  have hre : ((x : ℂ) + u * I).re = x := by simp
  have hl : HasDerivAt (fun z : ℂ => lob ((x : ℂ) + z * I)) (lobDeriv (x + u * I) * I) (u : ℂ) :=
    (hasDerivAt_lob (by rwa [hre]) (by rwa [hre])).comp (h := fun z : ℂ => (x : ℂ) + z * I) (u : ℂ)
      (by simpa using ((hasDerivAt_id (u : ℂ)).mul_const I).const_add (x : ℂ))
  refine hl.real_of_complex.congr_deriv ?_
  rw [mul_I_re, im_lobDeriv (by rwa [hre]) (by rwa [hre])]
  ring

/-- The argument of the sine is continuous along a vertical line. -/
theorem continuous_arg_sin (h₀ : 0 < x) (h₁ : x < π) :
    Continuous fun u : ℝ => arg (Complex.sin (x + u * I)) :=
  continuous_iff_continuousAt.2 fun u =>
    (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (re_sin_pos (by simpa) (by simpa))))).comp
      (f := fun u : ℝ => Complex.sin (x + u * I)) (by fun_prop)

/-- Over the strip the argument of the sine is an arc tangent. -/
theorem arg_sin_eq_arctan (h₀ : 0 < x) (h₁ : x < π) (s : ℝ) :
    arg (Complex.sin (x + s * I)) = Real.arctan (Real.cos x / Real.sin x * Real.tanh s) := by
  have hre : 0 < (Complex.sin (x + s * I)).re := re_sin_pos (by simpa) (by simpa)
  have h := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
  refine (Real.arctan_eq_of_tan_eq ?_ ⟨h.1, h.2⟩).symm
  rw [tan_arg, re_sin_add_mul_I, im_sin_add_mul_I, Real.tanh_eq_sinh_div_cosh, div_mul_div_comm]

/-- On the interval `(0, π)` the rate is `2 Λ`. -/
theorem re_lob_ofReal (h₀ : 0 < x) (h₁ : x < π) :
    (lob x).re = 2 * Hyperbolic.lobachevsky x := by
  have h := Canon.FiveTwo.re_dilog_real (div_pos h₀ Real.pi_pos) ((div_lt_one Real.pi_pos).2 h₁)
  rw [mul_div_cancel₀ x Real.pi_ne_zero, show Canon.lobachevsky x = Hyperbolic.lobachevsky x
    from rfl, ofReal_div] at h
  rw [eq_div_iff Real.pi_ne_zero, one_div] at h
  simp [lob, pow_two]
  linear_combination 2 * h

/-- The real part of `lob` is `height`. -/
theorem re_lob_add_mul_I (h₀ : 0 < x) (h₁ : x < π) (s : ℝ) :
    (lob (x + s * I)).re = height x s := by
  rw [height, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => hasDerivAt_re_lob_vert h₀ h₁ u)
    (((continuous_arg_sin h₀ h₁).const_mul 2).intervalIntegrable _ _), ← re_lob_ofReal h₀ h₁]
  simp

/-- The real part of `lob` is `height`. -/
theorem re_lob (h₀ : 0 < α.re) (h₁ : α.re < π) : (lob α).re = height α.re α.im := by
  rw [← re_lob_add_mul_I h₀ h₁, re_add_im]

/-- On the real line the height is twice Lobachevsky's function. -/
@[simp] theorem height_zero_right (x : ℝ) : height x 0 = 2 * Hyperbolic.lobachevsky x := by
  simp [height]

/-- At `x = 0` the height is `π |s|`. -/
theorem height_zero_left (s : ℝ) : height 0 s = π * |s| := by
  have hpos : ∀ u : ℝ, 0 < u → arg (Complex.sin (((0 : ℝ) : ℂ) + u * I)) = π / 2 := fun u hu =>
    arg_eq_pi_div_two_iff.2 ⟨by rw [re_sin_add_mul_I, Real.sin_zero, zero_mul],
      by rw [im_sin_add_mul_I, Real.cos_zero, one_mul]; exact Real.sinh_pos_iff.2 hu⟩
  have hneg : ∀ u : ℝ, u < 0 → arg (Complex.sin (((0 : ℝ) : ℂ) + u * I)) = -(π / 2) := fun u hu =>
    arg_eq_neg_pi_div_two_iff.2 ⟨by rw [re_sin_add_mul_I, Real.sin_zero, zero_mul],
      by rw [im_sin_add_mul_I, Real.cos_zero, one_mul]; exact Real.sinh_neg_iff.2 hu⟩
  rw [height, Hyperbolic.lobachevsky_zero, mul_zero, zero_add]
  rcases le_total 0 s with h | h
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => π) (Filter.Eventually.of_forall
      fun u hu => by
        rw [uIoc_of_le h] at hu
        rw [hpos u hu.1]; ring), intervalIntegral.integral_const, abs_of_nonneg h]
    simp [mul_comm]
  · rw [intervalIntegral.integral_congr_ae (g := fun _ => -π) ?_, intervalIntegral.integral_const,
      abs_of_nonpos h]
    · simp [mul_comm]
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hne hu
    rw [uIoc_of_ge h] at hu
    rw [hneg u (lt_of_le_of_ne hu.2 hne)]
    ring

/-- The real part of the potential over the strip. -/
theorem re_potential (p : ℤ) (hα₀ : 0 < α.re) (hα₁ : α.re < π) (hβ₀ : 0 < β.re)
    (hβ₁ : β.re < π) :
    (potential p α β).re = potentialBound p α.re β.re α.im β.im := by
  simp only [potentialBound, envelope, abs_of_pos hα₀, abs_of_pos hβ₀,
    max_eq_right (neg_nonpos.2 hα₀.le), max_eq_right (neg_nonpos.2 hβ₀.le), mul_zero, zero_mul,
    add_zero]
  rw [potential, add_re, add_re, add_re, re_lob hα₀ hα₁, re_lob hβ₀ hβ₁]
  simp [pow_two]
  ring

/-- Over the closed strip the sine has nonnegative real part. -/
theorem re_sin_nonneg (hx : x ∈ Icc 0 π) (u : ℝ) : 0 ≤ (Complex.sin (x + u * I)).re := by
  rw [re_sin_add_mul_I]
  exact mul_nonneg (Real.sin_nonneg_of_mem_Icc hx) (Real.cosh_pos u).le

/-- Over the closed strip the argument of the sine is odd in the imaginary part. -/
theorem arg_sin_neg (hx : x ∈ Icc 0 π) (u : ℝ) :
    arg (Complex.sin (x + (-u : ℝ) * I)) = -arg (Complex.sin (x + u * I)) := by
  have hne : arg (Complex.sin ((x : ℂ) + u * I)) ≠ π := fun h =>
    (arg_eq_pi_iff.1 h).1.not_ge (re_sin_nonneg hx u)
  rw [show (x : ℂ) + ((-u : ℝ) : ℂ) * I = starRingEnd ℂ (x + u * I) by simp, Complex.sin_conj,
    arg_conj, if_neg hne]

/-- The bound `|arg sin (x + i u)| ≤ π/2 - x` over `[0, π/2]`. -/
theorem abs_arg_sin_le (hx : x ∈ Icc 0 (π / 2)) (u : ℝ) :
    |arg (Complex.sin (x + u * I))| ≤ π / 2 - x := by
  have hc : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  rw [arg_of_re_nonneg (re_sin_nonneg ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩ u)]
  have h : |(Complex.sin (x + u * I)).im / ‖Complex.sin (x + u * I)‖| ≤ Real.cos x := by
    rcases eq_or_ne ‖Complex.sin (x + u * I)‖ 0 with h0 | h0
    · simpa [h0] using hc
    rw [abs_div, abs_norm, div_le_iff₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)),
      im_sin_add_mul_I, abs_mul, abs_of_nonneg hc, Complex.norm_def, normSq_sin_add_mul_I]
    refine mul_le_mul_of_nonneg_left (Real.abs_le_sqrt ?_) hc
    nlinarith
  have hcos : Real.arcsin (Real.cos x) = π / 2 - x := by
    rw [Real.arcsin_eq_pi_div_two_sub_arccos,
      Real.arccos_cos hx.1 (by linarith [hx.2, Real.pi_pos])]
  rw [abs_le] at h ⊢
  constructor
  · rw [← hcos, ← Real.arcsin_neg]
    exact Real.monotone_arcsin h.1
  · rw [← hcos]
    exact Real.monotone_arcsin h.2

/-- The integrand of `height` is integrable. -/
theorem intervalIntegrable_arg_sin (x a b : ℝ) :
    IntervalIntegrable (fun u : ℝ => 2 * arg (Complex.sin (x + u * I))) volume a b := by
  refine (intervalIntegrable_const (c := 2 * π)).mono_fun'
    ((measurable_arg.comp (by fun_prop)).const_mul 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun u => ?_)
  simpa [abs_mul] using abs_arg_le_pi _

/-- The height differs between two imaginary parts by the integral of twice the argument. -/
theorem height_sub (x s t : ℝ) :
    height x s - height x t = ∫ u in t..s, 2 * arg (Complex.sin (x + u * I)) := by
  rw [height, height, ← intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_arg_sin x 0 s) (intervalIntegrable_arg_sin x 0 t)]
  ring

/-- The height is Lipschitz with constant `π - 2 x` in the imaginary part. -/
theorem abs_height_sub_le (hx : x ∈ Icc 0 (π / 2)) (s t : ℝ) :
    |height x s - height x t| ≤ (π - 2 * x) * |s - t| := by
  rw [height_sub, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_two]
  linarith [abs_arg_sin_le hx u]

/-- The height is even in the imaginary part. -/
theorem height_neg (hx : x ∈ Icc 0 π) (s : ℝ) : height x (-s) = height x s := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := s)
    (fun u : ℝ => 2 * arg (Complex.sin (x + u * I)))
  rw [neg_zero] at h
  rw [height, height, intervalIntegral.integral_symm (-s) 0, ← h, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [arg_sin_neg hx u]
  ring

/-- The height changes sign under `x ↦ π - x`. -/
theorem height_pi_sub (hx : x ∈ Icc 0 π) (s : ℝ) : height (π - x) s = -height x s := by
  have hΛ : Hyperbolic.lobachevsky (π - x) = -Hyperbolic.lobachevsky x := by
    rw [sub_eq_neg_add, Hyperbolic.lobachevsky_add_pi, Hyperbolic.lobachevsky_neg]
  rw [height, height, hΛ, neg_add, ← mul_neg, ← intervalIntegral.integral_neg]
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show ((π - x : ℝ) : ℂ) + u * I = π - ((x : ℂ) + ((-u : ℝ) : ℂ) * I) by push_cast; ring,
    Complex.sin_pi_sub, arg_sin_neg hx u]
  ring

/-- The derivative of the height in the imaginary part. -/
theorem hasDerivAt_height_snd (h₀ : 0 < x) (h₁ : x < π) (s : ℝ) :
    HasDerivAt (height x) (2 * arg (Complex.sin (x + s * I))) s :=
  (hasDerivAt_re_lob_vert h₀ h₁ s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u => (re_lob_add_mul_I h₀ h₁ u).symm)

/-- The derivative of the height in the real part. -/
theorem hasDerivAt_height_fst (h₀ : 0 < x) (h₁ : x < π) (s : ℝ) :
    HasDerivAt (fun y => height y s)
      (-Real.log (4 * (Real.sin x ^ 2 + Real.sinh s ^ 2))) x := by
  have hre : ((x : ℂ) + s * I).re = x := by simp
  have hl : HasDerivAt (fun z : ℂ => lob (z + s * I)) (lobDeriv (x + s * I)) (x : ℂ) :=
    (hasDerivAt_lob (by rwa [hre]) (by rwa [hre])).comp_add_const (x : ℂ) ((s : ℂ) * I)
  refine (hl.real_of_complex.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [lobDeriv_eq (by rwa [hre]) (by rwa [hre])]
    have hp : 0 ≤ Real.sin x ^ 2 + Real.sinh s ^ 2 := by positivity
    simp [log_re, Complex.norm_def, normSq_sin_add_mul_I]
    rw [show (2 : ℝ) * √(Real.sin x ^ 2 + Real.sinh s ^ 2) =
        √(4 * (Real.sin x ^ 2 + Real.sinh s ^ 2)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq two_pos.le], Real.log_sqrt (mul_nonneg (by norm_num) hp)]
    ring
  · filter_upwards [Ioo_mem_nhds h₀ h₁] with y hy using (re_lob_add_mul_I hy.1 hy.2 s).symm

/-- Away from the real axis, and on it for `x = π/2`, the sine avoids the cut. -/
theorem sin_mem_slitPlane (hx : x ∈ Ioo (-(π / 2)) (3 * π / 2)) {u : ℝ} (hu : u ≠ 0) :
    Complex.sin (x + u * I) ∈ slitPlane := by
  rw [mem_slitPlane_iff, re_sin_add_mul_I, im_sin_add_mul_I]
  rcases lt_trichotomy x (π / 2) with h | h | h
  · exact Or.inr (mul_ne_zero (Real.cos_pos_of_mem_Ioo ⟨hx.1, h⟩).ne' (Real.sinh_ne_zero.2 hu))
  · left
    rw [h, Real.sin_pi_div_two, one_mul]
    exact Real.cosh_pos u
  · exact Or.inr (mul_ne_zero (Real.cos_neg_of_pi_div_two_lt_of_lt h (by linarith [hx.2])).ne
      (Real.sinh_ne_zero.2 hu))

/-- The height is jointly continuous near the closed strip. -/
theorem continuousOn_height :
    ContinuousOn (fun z : ℝ × ℝ => height z.1 z.2) (Ioo (-(π / 2)) (3 * π / 2) ×ˢ univ) := by
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith' _ (Real.toNNReal (2 * π))
    (fun x _ => ?_) fun s _ x hx => ?_
  · refine LipschitzOnWith.of_dist_le_mul fun a _ b _ => ?_
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity), height_sub,
      ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u _ => ?_
    simpa [abs_mul] using abs_arg_le_pi _
  · refine ((Hyperbolic.lobachevsky_continuous.continuousAt.const_mul 2).add
      (intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ => 2 * π) ?_ ?_
        intervalIntegrable_const ?_)).continuousWithinAt
    · exact Filter.Eventually.of_forall fun y =>
        ((measurable_arg.comp (by fun_prop)).const_mul 2).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun y => Filter.Eventually.of_forall fun u _ => by
        simpa [abs_mul] using abs_arg_le_pi _
    · filter_upwards [Measure.ae_ne volume (0 : ℝ)] with u hu _
      exact ((continuousAt_arg (sin_mem_slitPlane hx hu)).comp
        (f := fun y : ℝ => Complex.sin (y + u * I)) (by fun_prop)).const_mul 2

/-- The height is continuous in the real part on the closed strip. -/
theorem continuousOn_height_fst (s : ℝ) : ContinuousOn (fun y => height y s) (Icc 0 π) :=
  continuousOn_height.comp (f := fun y => (y, s)) (by fun_prop) fun y hy =>
    ⟨⟨by linarith [hy.1, Real.pi_pos], by linarith [hy.2, Real.pi_pos]⟩, mem_univ _⟩

/-- The product `(X - x) log (2 √(X² + sinh² s))`, `X = max |x| σ`, extends continuously to the
origin. -/
theorem continuous_max_sub_mul_log :
    Continuous fun q : ℝ × ℝ × ℝ => (max |q.2.1| q.1 - q.2.1) *
      Real.log (2 * Real.sqrt (max |q.2.1| q.1 ^ 2 + Real.sinh q.2.2 ^ 2)) := by
  refine continuous_iff_continuousAt.2 fun q => ?_
  set R : ℝ × ℝ × ℝ → ℝ :=
    fun q => 2 * Real.sqrt (max |q.2.1| q.1 ^ 2 + Real.sinh q.2.2 ^ 2)
  have hR : Continuous R := by fun_prop
  by_cases h : R q = 0
  · have hb : ∀ q' : ℝ × ℝ × ℝ,
        ‖(max |q'.2.1| q'.1 - q'.2.1) * Real.log (R q')‖ ≤ |R q' * Real.log (R q')| := fun q' => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h0 : 0 ≤ max |q'.2.1| q'.1 := (abs_nonneg _).trans (le_max_left _ _)
      have hX : max |q'.2.1| q'.1 ≤ Real.sqrt (max |q'.2.1| q'.1 ^ 2 + Real.sinh q'.2.2 ^ 2) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
      calc |max |q'.2.1| q'.1 - q'.2.1| ≤ |max |q'.2.1| q'.1| + |q'.2.1| := abs_sub _ _
        _ ≤ 2 * max |q'.2.1| q'.1 := by
          rw [abs_of_nonneg h0, two_mul]; exact add_le_add le_rfl (le_max_left _ _)
        _ ≤ |R q'| := (mul_le_mul_of_nonneg_left hX two_pos.le).trans (le_abs_self _)
    have hz : (max |q.2.1| q.1 - q.2.1) * Real.log (R q) = 0 := by simp [h]
    have hlim : Filter.Tendsto (fun q' => |R q' * Real.log (R q')|) (nhds q) (nhds 0) := by
      simpa [h] using ((Real.continuous_mul_log.comp hR).abs.tendsto q)
    show Filter.Tendsto (fun q' => (max |q'.2.1| q'.1 - q'.2.1) * Real.log (R q')) (nhds q)
      (nhds ((max |q.2.1| q.1 - q.2.1) * Real.log (R q)))
    rw [hz]
    exact squeeze_zero_norm hb hlim
  · exact (show Continuous fun q : ℝ × ℝ × ℝ => max |q.2.1| q.1 - q.2.1 by
      fun_prop).continuousAt.mul (hR.continuousAt.log h)

/-- The envelope is jointly continuous. -/
theorem continuousOn_envelope :
    ContinuousOn (fun z : ℝ × ℝ => envelope z.1 z.2) (Ioo (-π) π ×ˢ univ) := by
  refine (continuousOn_height.comp (f := fun z : ℝ × ℝ => (|z.1|, z.2)) (by fun_prop)
    fun z hz => ⟨⟨by linarith [abs_nonneg z.1, Real.pi_pos], ?_⟩, mem_univ _⟩).add ?_
  · linarith [abs_lt.2 hz.1, Real.pi_pos]
  · refine (((continuous_max_sub_mul_log.comp
      (f := fun z : ℝ × ℝ => ((0 : ℝ), z)) (by fun_prop)).const_mul 2).congr
        fun z => ?_).continuousOn
    rcases le_total 0 z.1 with h | h
    · simp [abs_of_nonneg h, max_eq_left h, max_eq_right (neg_nonpos.2 h)]
    · simp [abs_of_nonpos h, max_eq_left (neg_nonneg.2 h)]
      ring

/-- To the right of `0` the envelope is the height. -/
theorem envelope_of_nonneg (hx : 0 ≤ x) (s : ℝ) : envelope x s = height x s := by
  simp [envelope, abs_of_nonneg hx, max_eq_right (neg_nonpos.2 hx)]

/-- The real part of the cotangent. -/
theorem re_cot_add_mul_I (x u : ℝ) : (Complex.cot (x + u * I)).re =
    Real.sin x * Real.cos x / (Real.sin x ^ 2 + Real.sinh u ^ 2) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.div_re, normSq_sin_add_mul_I, re_sin_add_mul_I,
    im_sin_add_mul_I, Complex.cos_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh,
    ← ofReal_sinh]
  simp only [sub_re, sub_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  rw [← add_div]
  congr 1
  linear_combination Real.sin x * Real.cos x * Real.cosh_sq u

/-- The derivative of the argument of the sine along a vertical line. -/
theorem hasDerivAt_arg_sin (h₀ : 0 < x) (h₁ : x < π) (u : ℝ) :
    HasDerivAt (fun v : ℝ => arg (Complex.sin (x + v * I)))
      (Complex.cot (x + u * I)).re u := by
  have hre : ((x : ℂ) + u * I).re = x := by simp
  have hl : HasDerivAt (fun z : ℂ => log (Complex.sin ((x : ℂ) + z * I)))
      (Complex.cos (x + u * I) * I / Complex.sin (x + u * I)) (u : ℂ) :=
    ((Complex.hasDerivAt_sin _).comp (h := fun z : ℂ => (x : ℂ) + z * I) (u : ℂ)
      (by simpa using ((hasDerivAt_id (u : ℂ)).mul_const I).const_add (x : ℂ))).clog
      (mem_slitPlane_iff.2 (Or.inl (re_sin_pos (by rwa [hre]) (by rwa [hre]))))
  refine (((hl.mul_const (-I)).real_of_complex).congr_deriv ?_).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun v => by simp [log_im])
  rw [Complex.cot_eq_cos_div_sin]
  congr 1
  linear_combination -(Complex.cos (x + u * I) / Complex.sin (x + u * I)) * I_mul_I

/-- Over `(0, π/2)` the height is strictly convex in the imaginary part. -/
theorem strictConvexOn_height (hx : x ∈ Ioo 0 (π / 2)) : StrictConvexOn ℝ univ (height x) := by
  have h₁ : x < π := by linarith [hx.2, Real.pi_pos]
  refine StrictMono.strictConvexOn_univ_of_deriv
    (continuous_iff_continuousAt.2 fun u => (hasDerivAt_height_snd hx.1 h₁ u).continuousAt) ?_
  rw [funext fun u => (hasDerivAt_height_snd hx.1 h₁ u).deriv]
  exact strictMono_of_hasDerivAt_pos (fun u => (hasDerivAt_arg_sin hx.1 h₁ u).const_mul 2)
    fun u => mul_pos two_pos (by
      have hs := Real.sin_pos_of_pos_of_lt_pi hx.1 h₁
      have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
      rw [re_cot_add_mul_I]
      positivity)

/-- Over `[0, π/2]` the height is convex in the imaginary part. -/
theorem convexOn_height (hx : x ∈ Icc 0 (π / 2)) : ConvexOn ℝ univ (height x) := by
  rcases hx.1.eq_or_lt with h | h
  · rw [← h, funext height_zero_left]
    exact (convexOn_univ_norm.smul Real.pi_pos.le)
  rcases hx.2.eq_or_lt with h' | h'
  · have hz : height x = fun _ => height x 0 := funext fun s => sub_eq_zero.1 (abs_eq_zero.1
      (le_antisymm ((abs_height_sub_le hx s 0).trans (le_of_eq (by rw [h']; ring))) (abs_nonneg _)))
    rw [hz]
    exact convexOn_const _ convex_univ
  · exact (strictConvexOn_height ⟨h, h'⟩).convexOn

/-- Over `[0, π/2]` the height is at least its value on the real line. -/
theorem height_zero_le (hx : x ∈ Icc 0 (π / 2)) (s : ℝ) :
    2 * Hyperbolic.lobachevsky x ≤ height x s := by
  have h := (convexOn_height hx).2 (mem_univ s) (mem_univ (-s))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [height_neg ⟨hx.1, by linarith [hx.2, Real.pi_pos]⟩,
    show (1 / 2 : ℝ) * s + 1 / 2 * -s = 0 by ring, height_zero_right] at h
  linarith

/-- Over `[0, π/2]` the height is strictly concave in the real part. -/
theorem strictConcaveOn_height (s : ℝ) :
    StrictConcaveOn ℝ (Icc 0 (π / 2)) fun y => height y s := by
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
    ((continuousOn_height_fst s).mono (Icc_subset_Icc_right (by linarith [Real.pi_pos]))) ?_
  rw [interior_Icc]
  intro a ha b hb hab
  have hπ := Real.pi_pos
  rw [(hasDerivAt_height_fst ha.1 (by linarith [ha.2]) s).deriv,
    (hasDerivAt_height_fst hb.1 (by linarith [hb.2]) s).deriv]
  have h := Real.strictMonoOn_sin ⟨by linarith [ha.1], ha.2.le⟩
    ⟨by linarith [hb.1], hb.2.le⟩ hab
  have ha' := Real.sin_pos_of_pos_of_lt_pi ha.1 (by linarith [ha.2])
  refine neg_lt_neg (Real.log_lt_log (by positivity) ?_)
  nlinarith

/-- The rate of a factor commutes with conjugation. -/
theorem lob_conj (h₀ : 0 < α.re) (h₁ : α.re < π) :
    lob (starRingEnd ℂ α) = starRingEnd ℂ (lob α) := by
  set f : ℂ → ℂ := fun z => lob z - (starRingEnd ℂ ∘ lob ∘ starRingEnd ℂ) z with hf
  set S : Set ℂ := {z | 0 < z.re} ∩ {z | z.re < π}
  have hd : ∀ z ∈ S, HasDerivAt f 0 z := fun z hz => by
    have hz' : starRingEnd ℂ z ∈ S := by simpa [S, conj_re] using hz
    have h := (hasDerivAt_lob hz'.1 hz'.2).conj_conj
    have e : lobDeriv (starRingEnd ℂ z) = starRingEnd ℂ (lobDeriv z) := by
      rw [lobDeriv_eq hz'.1 hz'.2, lobDeriv_eq hz.1 hz.2, map_mul, map_neg, map_ofNat,
        Complex.sin_conj, ← log_conj _ (slitPlane_arg_ne_pi
          (mem_slitPlane_iff.2 (Or.inl (re_two_mul_sin_pos hz.1 hz.2)))), map_mul, map_ofNat]
    rw [Complex.conj_conj, e, Complex.conj_conj] at h
    exact ((hasDerivAt_lob hz.1 hz.2).sub h).congr_deriv (sub_self _)
  have hc : Convex ℝ S := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt π)
  have hS : IsOpen S := (isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_re continuous_const)
  have hm : ((π / 2 : ℝ) : ℂ) ∈ S := by
    constructor <;> simp [Real.pi_pos]
  have key := hS.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd z hz).deriv)
    (show starRingEnd ℂ α ∈ S from ⟨by simpa using h₀, by simpa using h₁⟩) hm
  have hzero : f ((π / 2 : ℝ) : ℂ) = 0 := by
    have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
    have h0 : lob ((π / 2 : ℝ) : ℂ) = 0 := by
      simp [lob, show (π : ℂ) / 2 / π = 1 / 2 by field_simp]
    simp only [hf, Function.comp_apply, conj_ofReal, h0, map_zero, sub_zero]
  rw [hzero] at key
  simpa [hf, sub_eq_zero] using key

/-- Conjugation exchanges the slopes `p` and `-p` and the two variables. -/
theorem potential_conj (hα₀ : 0 < α.re) (hα₁ : α.re < π) (hβ₀ : 0 < β.re) (hβ₁ : β.re < π) :
    potential (-p) (starRingEnd ℂ β) (starRingEnd ℂ α) = starRingEnd ℂ (potential p α β) := by
  simp only [potential, lob_conj hα₀ hα₁, lob_conj hβ₀ hβ₁, map_add, map_mul, map_div₀, map_pow,
    map_sub, map_ofNat, conj_I, conj_ofReal, map_intCast]
  push_cast
  ring

/-- On the square the bound is strictly concave in the real parts. -/
theorem strictConcaveOn_potentialBound (p : ℤ) (s t : ℝ) :
    StrictConcaveOn ℝ (Icc 0 (π / 2) ×ˢ Icc 0 (π / 2))
      fun z : ℝ × ℝ => potentialBound p z.1 z.2 s t := by
  refine ⟨(convex_Icc _ _).prod (convex_Icc _ _), fun z hz w hw hne a b ha hb hab => ?_⟩
  have hm := ((convex_Icc (0 : ℝ) (π / 2)).prod (convex_Icc _ _)) hz hw ha.le hb.le hab
  simp only [potentialBound, smul_eq_mul, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd]
  rw [envelope_of_nonneg hz.1.1, envelope_of_nonneg hz.2.1, envelope_of_nonneg hw.1.1,
    envelope_of_nonneg hw.2.1, envelope_of_nonneg (by simpa using hm.1.1),
    envelope_of_nonneg (by simpa using hm.2.1)]
  have h1 := (strictConcaveOn_height s).concaveOn.2 hz.1 hw.1 ha.le hb.le hab
  have h2 := (strictConcaveOn_height t).concaveOn.2 hz.2 hw.2 ha.le hb.le hab
  simp only [smul_eq_mul] at h1 h2
  have hlin : (π + p * ((a * z.2 + b * w.2) - (a * z.1 + b * w.1)) / 2) * (t - s) =
      a * ((π + p * (z.2 - z.1) / 2) * (t - s)) + b * ((π + p * (w.2 - w.1) / 2) * (t - s)) := by
    linear_combination (-(π * (t - s))) * hab
  rcases not_and_or.1 (mt Prod.ext_iff.2 hne) with h | h
  · have := (strictConcaveOn_height s).2 hz.1 hw.1 h ha hb hab
    simp only [smul_eq_mul] at this
    linear_combination this + h2 + hlin
  · have := (strictConcaveOn_height t).2 hz.2 hw.2 h ha hb hab
    simp only [smul_eq_mul] at this
    linear_combination this + h1 + hlin

/-- On the square the bound is convex in the imaginary parts. -/
theorem convexOn_potentialBound (p : ℤ) {a b : ℝ} (ha : a ∈ Icc 0 (π / 2))
    (hb : b ∈ Icc 0 (π / 2)) :
    ConvexOn ℝ univ fun z : ℝ × ℝ => potentialBound p a b z.1 z.2 := by
  refine ⟨convex_univ, fun z _ w _ μ ν hμ hν hμν => ?_⟩
  have h1 := (convexOn_height ha).2 (mem_univ z.1) (mem_univ w.1) hμ hν hμν
  have h2 := (convexOn_height hb).2 (mem_univ z.2) (mem_univ w.2) hμ hν hμν
  simp only [potentialBound, envelope_of_nonneg ha.1, envelope_of_nonneg hb.1, smul_eq_mul,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h1 h2 ⊢
  linear_combination h1 + h2

end WRT.FigureEightAsymptotics

end
