import Canon.Topology.Knot.VolumeConjecture.DehnFilling
import Canon.Lemmas.Dilogarithm.NegativeReal
import Canon.Lemmas.KZAssociator.Values
import Canon.Lemmas.StateIntegral.Volume
import Canon.Analysis.SpecialFunctions.Dilogarithm.Core.Sanity

namespace FigureEightKnot.Sanity

open Complex

/-! ### The potential function `H(ζ, η)` -/

/-- The principal logarithm of `2` is the real logarithm. -/
theorem log_two : log (2 : ℂ) = (Real.log 2 : ℝ) := by
  rw [ofReal_log (by norm_num), ofReal_ofNat]

/-- `-2` and `-1/2` as negatives of real numbers. -/
theorem neg_two_eq : (2 : ℂ) / -1 = -((2 : ℝ) : ℂ) := by
  push_cast; ring

/-- `-1/2` as the negative of a real number. -/
theorem neg_half_eq : (1 : ℂ) / (2 * -1) = -(((1 / 2 : ℝ)) : ℂ) := by
  push_cast; ring

/-- Formula (5.2): the two dilogarithms and the product of logarithms. -/
theorem potentialFunction_eq (ζ η : ℂ) :
    potentialFunction ζ η = dilog (1 / (ζ * η)) - dilog (ζ / η) + log ζ * log η :=
  rfl

/-- Example in the source's domain: at `ζ = -1`, `η = 2` both dilogarithms are taken at `-1/2` and
cancel, and `H(-1, 2) = πi · log 2`. -/
theorem potentialFunction_neg_one_two :
    potentialFunction (-1) 2 = Real.pi * I * (Real.log 2 : ℝ) := by
  have h : (1 : ℂ) / (-1 * 2) = -1 / 2 := by norm_num
  rw [potentialFunction, h, sub_self, zero_add, log_neg_one, log_two]

/-- Example in the source's domain: at `ζ = 2`, `η = -1` the value is
`Li₂(-1/2) - Li₂(-2) + πi · log 2`, with imaginary part `π log 2`. -/
theorem potentialFunction_two_neg_one_im :
    (potentialFunction 2 (-1)).im = Real.pi * Real.log 2 := by
  rw [potentialFunction, neg_two_eq, neg_half_eq, log_neg_one, log_two, add_im, sub_im,
    dilog_neg_ofReal_im (by norm_num), dilog_neg_ofReal_im (by norm_num), mul_im, ofReal_re,
    ofReal_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- At `ζ = 2`, `η = -1` the real part is `Li₂(-1/2) - Li₂(-2)`, which is positive: the
dilogarithm increases along the negative real axis. -/
theorem potentialFunction_two_neg_one_re_pos : 0 < (potentialFunction 2 (-1)).re := by
  rw [potentialFunction, neg_two_eq, neg_half_eq, log_neg_one, log_two, add_re, sub_re, mul_re,
    ofReal_re, ofReal_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  have h := dilog_neg_ofReal_re_lt (a := 1 / 2) (b := 2) (by norm_num) (by norm_num)
  linarith

/-- The function is not symmetric in its two arguments: `H(2, -1) ≠ H(-1, 2)`. -/
theorem potentialFunction_two_neg_one_ne :
    potentialFunction 2 (-1) ≠ potentialFunction (-1) 2 := fun h => by
  have h1 := potentialFunction_two_neg_one_re_pos
  rw [h, potentialFunction_neg_one_two, mul_re, mul_re, mul_im, ofReal_re, ofReal_im, ofReal_im,
    I_re, I_im] at h1
  norm_num at h1

/-- Inverting `ζ` exchanges the two dilogarithms and changes the sign of `log ζ`, so
`H(ζ⁻¹, η) = -H(ζ, η)` off the negative real axis. -/
theorem potentialFunction_inv_left (ζ η : ℂ) (hζ : ζ.arg ≠ Real.pi) :
    potentialFunction ζ⁻¹ η = -potentialFunction ζ η := by
  have h1 : 1 / (ζ⁻¹ * η) = ζ / η := by
    rw [one_div, mul_inv, inv_inv, div_eq_mul_inv]
  have h2 : ζ⁻¹ / η = 1 / (ζ * η) := by
    rw [one_div, mul_inv, div_eq_mul_inv]
  rw [potentialFunction, potentialFunction, h1, h2, log_inv _ hζ]
  ring

/-- At `ζ = 1` the function vanishes for every `η`. -/
theorem potentialFunction_one_left (η : ℂ) : potentialFunction 1 η = 0 := by
  rw [potentialFunction, one_mul, log_one, zero_mul, sub_self, zero_add]

/-- Inside the unit disc `Complex.dilog` is the sum of the series `∑ zⁿ / n²`. -/
theorem dilog_eq_li2 {z : ℂ} (hz : ‖z‖ < 1) : dilog z = KZAssociator.li2 z := by
  rw [KZAssociator.li2, ← (DilogarithmCoreSanity.hasSum_dilog hz).tsum_eq]
  exact tsum_congr fun i => div_eq_inv_mul _ _

/-- Inside the punctured unit disc the derivative of `Li₂` is `-log (1 - z) / z`. -/
theorem hasDerivAt_dilog {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    HasDerivAt dilog (-log (1 - z) / z) z := by
  refine (KZAssociator.hasDerivAt_li2 hz0 hz).congr_of_eventuallyEq ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hz)] with w hw
  exact dilog_eq_li2 (mem_ball_zero_iff.1 hw)

/-- The derivative in the first variable, as in the source's search for the saddle point: where
both dilogarithms are given by their power series (`|1/(xη)| < 1` and `|x/η| < 1`) and `x` is off
the cut of the logarithm,
`∂H/∂x (x, η) = (log (1 - 1/(xη)) + log (1 - x/η) + log η) / x`. -/
theorem hasDerivAt_potentialFunction {x η : ℂ} (hx : x ∈ slitPlane) (hη : η ≠ 0)
    (h1 : ‖1 / (x * η)‖ < 1) (h2 : ‖x / η‖ < 1) :
    HasDerivAt (fun y => potentialFunction y η)
      ((log (1 - 1 / (x * η)) + log (1 - x / η) + log η) / x) x := by
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  have d1 : HasDerivAt (fun y : ℂ => 1 / (y * η)) (-(1 / (x ^ 2 * η))) x := by
    have h := ((hasDerivAt_id x).mul_const η).inv (mul_ne_zero hx0 hη)
    simp only [id, one_mul] at h
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    · field_simp
    · simp [one_div]
  have d2 : HasDerivAt (fun y : ℂ => y / η) (1 / η) x := (hasDerivAt_id x).div_const η
  have e1 := (hasDerivAt_dilog (one_div_ne_zero (mul_ne_zero hx0 hη)) h1).comp x d1
  have e2 := (hasDerivAt_dilog (div_ne_zero hx0 hη) h2).comp x d2
  have e3 := ((hasDerivAt_id x).clog hx).mul_const (log η)
  refine ((e1.sub e2).add e3).congr_deriv ?_
  simp only [id]
  field_simp
  ring

/-- The region of the derivative formula is not empty: at `η = 3` and `x = 1` the derivative is
`2 log (2/3) + log 3`. -/
theorem hasDerivAt_potentialFunction_three_one :
    HasDerivAt (fun y => potentialFunction y 3) (2 * log (2 / 3) + log 3) 1 := by
  have h := hasDerivAt_potentialFunction (x := 1) (η := 3) one_mem_slitPlane (by norm_num)
    (by norm_num) (by norm_num)
  refine h.congr_deriv ?_
  norm_num
  ring

/-- The source's equation for the saddle point, free of the branch of the logarithm: in the same
region `x · ∂H/∂x (x, η)` is a logarithm of `η + η⁻¹ - x - x⁻¹`. -/
theorem exp_mul_deriv_potentialFunction {x η : ℂ} (hx : x ∈ slitPlane) (hη : η ≠ 0)
    (h1 : ‖1 / (x * η)‖ < 1) (h2 : ‖x / η‖ < 1) :
    exp (x * deriv (fun y => potentialFunction y η) x) = η + η⁻¹ - x - x⁻¹ := by
  have hx0 : x ≠ 0 := slitPlane_ne_zero hx
  have ha : 1 - 1 / (x * η) ≠ 0 := fun h => by
    rw [(sub_eq_zero.1 h).symm, norm_one] at h1
    exact lt_irrefl _ h1
  have hb : 1 - x / η ≠ 0 := fun h => by
    rw [(sub_eq_zero.1 h).symm, norm_one] at h2
    exact lt_irrefl _ h2
  rw [(hasDerivAt_potentialFunction hx hη h1 h2).deriv, mul_div_cancel₀ _ hx0, exp_add, exp_add,
    exp_log ha, exp_log hb, exp_log hη]
  field_simp
  ring

/-- At a critical point `y` of `x ↦ H(x, η)` in that region, `y + y⁻¹ = η + η⁻¹ - 1`: the
source's equation for the saddle point `y`, with `η = exp θ`. -/
theorem add_inv_eq_of_deriv_potentialFunction_eq_zero {y η : ℂ} (hy : y ∈ slitPlane) (hη : η ≠ 0)
    (h1 : ‖1 / (y * η)‖ < 1) (h2 : ‖y / η‖ < 1)
    (h : deriv (fun x => potentialFunction x η) y = 0) : y + y⁻¹ = η + η⁻¹ - 1 := by
  have h3 := exp_mul_deriv_potentialFunction hy hη h1 h2
  rw [h, mul_zero, exp_zero] at h3
  linear_combination h3

end FigureEightKnot.Sanity

namespace ComplementaryLemmas.FigureEightPotential

open Complex FigureEightKnot FigureEightKnot.Sanity

/-- At the complete hyperbolic structure `x = exp u` is `1` and the saddle point is
`y = exp (-πi/3)`, a solution of `y + y⁻¹ = x + x⁻¹ - 1`. There the function gives `i` times the
volume of the complement of the figure-eight knot. -/
theorem potentialFunction_complete :
    potentialFunction (exp (-(Real.pi * I / 3))) 1 = Hyperbolic.figureEightVolume 0 * I := by
  have e1 : (1 : ℂ) / (exp (-(Real.pi * I / 3)) * 1) = exp ((Real.pi / 3 : ℝ) * I) := by
    rw [mul_one, one_div, ← exp_neg]
    congr 1
    push_cast
    ring
  have e2 : exp (-(Real.pi * I / 3)) / 1 = exp ((5 * Real.pi / 3 : ℝ) * I) := by
    rw [div_one, exp_eq_exp_iff_exists_int]
    exact ⟨-1, by push_cast; ring⟩
  have hi : (5 * Real.pi / 3 : ℝ) / 2 = -(Real.pi / 3 / 2) + Real.pi := by ring
  have hπ := Real.pi_pos
  rw [potentialFunction, e1, e2, log_one, mul_zero, add_zero,
    ← two_mul_im_dilog_eq_figureEightVolume,
    show (Real.pi : ℂ) * I / 3 = ((Real.pi / 3 : ℝ) : ℂ) * I by push_cast; ring]
  refine Complex.ext ?_ ?_
  · rw [sub_re, dilog_exp_mul_I_re (by positivity) (by linarith),
      dilog_exp_mul_I_re (by positivity) (by linarith), re_ofReal_mul, I_re, mul_zero]
    ring
  · rw [sub_im, dilog_exp_mul_I_im, dilog_exp_mul_I_im, hi, Hyperbolic.lobachevsky_add_pi,
      Hyperbolic.lobachevsky_neg, im_ofReal_mul, I_im]
    ring

/-- The source's derivation of the function from the coloured Jones polynomial: in
`J_N(exp (θ/N)) = ∑ⱼ exp (jθ) ∏ₖ (1 - exp (-θ - kθ/N)) (1 - exp (-θ + kθ/N))`, with the product over
`1 ≤ k ≤ j`, the logarithm of the term `j = sN` is about `N` times the left-hand side, a Riemann sum
being replaced by its integral. This is `H(ζ, η) / θ` for `ζ = exp (sθ)` and `η = exp θ`. -/
theorem add_integral_eq_potentialFunction_div {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) (hs1 : s < 1) :
    s * θ + ∫ t in (0 : ℝ)..s, (log (1 - exp (-θ - t * θ)) + log (1 - exp (-θ + t * θ))) =
      potentialFunction (exp (s * θ)) (exp θ) / θ := by
  have hlt : ∀ t ∈ Set.uIcc 0 s, ‖exp (-θ - t * θ)‖ < 1 ∧ ‖exp (-θ + t * θ)‖ < 1 := by
    intro t ht
    rw [Set.uIcc_of_le hs] at ht
    rw [norm_exp, norm_exp, Real.exp_lt_one_iff, Real.exp_lt_one_iff]
    have h1 : 0 ≤ t * θ := mul_nonneg ht.1 hθ.le
    have h2 : t * θ < θ := mul_lt_of_lt_one_left hθ (ht.2.trans_lt hs1)
    constructor <;> simp <;> linarith
  have hmem : ∀ {z : ℂ}, ‖z‖ < 1 → 1 - z ∈ slitPlane := fun {z} hz ↦
    mem_slitPlane_of_norm_lt_one (z := -z) (by rwa [norm_neg])
  have hd : ∀ t ∈ Set.uIcc 0 s, HasDerivAt
      (fun t : ℝ ↦ (dilog (exp (-θ - t * θ)) - dilog (exp (-θ + t * θ))) / θ)
      (log (1 - exp (-θ - t * θ)) + log (1 - exp (-θ + t * θ))) t := by
    intro t ht
    have hθ0 : (θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hθ.ne'
    have h1 : HasDerivAt (fun w : ℂ ↦ exp (-θ - w * θ)) (exp (-θ - t * θ) * -θ) t := by
      simpa using (((hasDerivAt_id (t : ℂ)).mul_const (θ : ℂ)).const_sub (-θ : ℂ)).cexp
    have h2 : HasDerivAt (fun w : ℂ ↦ exp (-θ + w * θ)) (exp (-θ + t * θ) * θ) t := by
      simpa using (((hasDerivAt_id (t : ℂ)).mul_const (θ : ℂ)).const_add (-θ : ℂ)).cexp
    have h := ((((hasDerivAt_dilog (exp_ne_zero _) (hlt t ht).1).comp (t : ℂ) h1).sub
      ((hasDerivAt_dilog (exp_ne_zero _) (hlt t ht).2).comp (t : ℂ) h2)).div_const
        (θ : ℂ)).comp_ofReal
    refine h.congr_deriv ?_
    field_simp
    ring
  have hlog : ∀ x : ℝ, log (exp (x : ℂ)) = x := fun x ↦
    log_exp (by simpa using Real.pi_pos) (by simpa using Real.pi_pos.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · have hθ0 : (θ : ℂ) ≠ 0 := ofReal_ne_zero.2 hθ.ne'
    have e1 : 1 / (exp (s * θ) * exp θ) = exp (-θ - s * θ) := by
      rw [← exp_add, one_div, ← exp_neg]
      ring_nf
    have e2 : exp (s * θ) / exp θ = exp (-θ + s * θ) := by
      rw [← exp_sub]
      ring_nf
    rw [potentialFunction, e1, e2, hlog, ← ofReal_mul, hlog]
    push_cast
    simp only [zero_mul, sub_zero, add_zero, sub_self, zero_div]
    field_simp
    ring
  · refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    refine ContinuousAt.continuousWithinAt (ContinuousAt.add ?_ ?_)
    · exact ContinuousAt.clog (by fun_prop) (hmem (hlt t ht).1)
    · exact ContinuousAt.clog (by fun_prop) (hmem (hlt t ht).2)

end ComplementaryLemmas.FigureEightPotential
