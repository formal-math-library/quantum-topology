import Canon.KnotResurgence.Proofs.Continuation.Segments
import Canon.Lemmas.SixJ.Laplace
import Canon.Lemmas.TwistKnots.SequentialLimit
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.InnerTerm

/-!
# The inner integral of the twist knots

Laplace's method for the integral of the weights over the difference of the inner colours: locally
uniformly in the outer colour it is `exp (N innerRate u)` times a limit.

## Main definitions

* `KashaevVolumeConjecture.TwistKnots.innerIntegral`: the integral, times `N ^ 3`.
* `KashaevVolumeConjecture.TwistKnots.innerLimit`: the limit.

## Main results

* `KashaevVolumeConjecture.TwistKnots.tendsto_innerIntegral`: the limit along a sequence of colours.
-/

noncomputable section

open Complex Set Filter Topology
open WRT.FigureEightAsymptotics (factor factorExponent factor_eq lob lobDeriv)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {N : ℕ} {u τ : ℂ}

/-- The integral of the weights over the difference of the inner colours, times `N ^ 3`. -/
def innerIntegral (N : ℕ) (u : ℂ) : ℂ :=
  (N : ℂ) ^ 3 * ∫ τ : ℝ in -(23 / 200 : ℝ)..23 / 200, innerTerm N u τ

/-- The limit of the integral without its exponential part. -/
def innerLimit (u : ℂ) : ℂ :=
  cexp ((lobDeriv (π / 4 + π * u / 2) + lobDeriv (π / 4 - π * u / 2)) / 4) *
    cexp (-(log 2 / 2))

/-- The limit as it comes out of the Gaussian integral. -/
theorem innerLimit_eq (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    cexp (lobDeriv (π / 4 - π * u / 2) / 2) *
      (2 * π / (4 * π * Complex.cot (π / 4 - π * u / 2))) ^ (1 / 2 : ℂ) = innerLimit u := by
  have hπ := Real.pi_pos
  have hπC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  obtain ⟨h1, h2⟩ := re_angle_mem hu
  have hs := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h1.1 (by linarith [h1.2])
  have hs' := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h2.1 (by linarith [h2.2])
  have hne : 2 * Complex.sin (π / 4 + π * u / 2) ≠ 0 := fun h => by simp [h] at hs
  have hne' : 2 * Complex.sin (π / 4 - π * u / 2) ≠ 0 := fun h => by simp [h] at hs'
  have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hs))
  have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hs'))
  have hcos : Complex.cos (π / 4 - π * u / 2) = Complex.sin (π / 4 + π * u / 2) := by
    rw [← Complex.sin_pi_div_two_sub]
    ring_nf
  have e : 2 * π / (4 * π * Complex.cot (π / 4 - π * u / 2)) =
      cexp (log (2 * Complex.sin (π / 4 - π * u / 2)) -
        log (2 * Complex.sin (π / 4 + π * u / 2)) - log 2) := by
    rw [exp_sub, exp_sub, exp_log hne, exp_log hne', exp_log two_ne_zero,
      Complex.cot_eq_cos_div_sin, hcos]
    field_simp
    norm_num
  have harg : arg (2 : ℂ) = 0 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, arg_ofReal_of_nonneg two_pos.le]
  rw [cpow_def_of_ne_zero (e ▸ exp_ne_zero _), e, log_exp, innerLimit, ← exp_add, ← exp_add,
    WRT.FigureEightAsymptotics.lobDeriv_eq h1.1 (by linarith [h1.2]),
    WRT.FigureEightAsymptotics.lobDeriv_eq h2.1 (by linarith [h2.2])]
  · congr 1
    ring
  all_goals
    simp only [sub_im, log_im, harg]
    linarith

/-- The limit of the integral has no zero. -/
theorem innerLimit_ne_zero (u : ℂ) : innerLimit u ≠ 0 := mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)

/-- The limit is even. -/
theorem innerLimit_neg (u : ℂ) : innerLimit (-u) = innerLimit u := by
  simp only [innerLimit, mul_neg, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [add_comm (lobDeriv _)]

/-- The strip of the outer colour. -/
def colourStrip : Set ℂ := {u | |u.re| < 13 / 50}

/-- The strip of the outer colour is open. -/
theorem isOpen_colourStrip : IsOpen colourStrip :=
  isOpen_lt (continuous_abs.comp continuous_re) continuous_const

/-- The derivative of the inner integral is the integral of the derivative. -/
theorem hasDerivAt_innerIntegral (hN : 2 ≤ N) (hu : u ∈ colourStrip) :
    HasDerivAt (innerIntegral N)
      ((N : ℂ) ^ 3 * ∫ τ : ℝ in -(23 / 200 : ℝ)..23 / 200, innerDeriv N u τ) u := by
  have hmem : ∀ u ∈ colourStrip, ∀ t ∈ Icc (0 : ℝ) 1,
      π / 2 + π * u ∈ angleStrip ∧
        innerAngle N u + π * ((23 / 100 * t + -(23 / 200) : ℝ) : ℂ) ∈ angleStrip ∧
          innerAngle N u - π * ((23 / 100 * t + -(23 / 200) : ℝ) : ℂ) ∈ angleStrip :=
    fun u hu t ht => by
    obtain ⟨h0, -, h1, h2⟩ := angles_mem (τ := ((23 / 100 * t + -(23 / 200) : ℝ) : ℂ)) hN
      (le_of_lt hu) le_rfl (by rw [ofReal_re, abs_le]; constructor <;> linarith [ht.1, ht.2])
      (by simp)
    exact ⟨angleBox_subset _ h0, angleBox_subset _ h1, angleBox_subset _ h2⟩
  have hf := (WRT.FigureEightAsymptotics.differentiableOn_factor
    (r := 2 * N) (by omega)).continuousOn
  have ha : Continuous (innerAngle N) := by unfold innerAngle; fun_prop
  have h := ConjectureProofs.Resurgence.hasDerivAt_intervalIntegral_of_holomorphic
    isOpen_colourStrip (k := fun u t => innerTerm N u ((23 / 100 * t + -(23 / 200) : ℝ) : ℂ))
    ((hf.comp (by fun_prop) fun p hp => (hmem p.1 hp.1 p.2 hp.2).1).mul
      (((hf.comp (by fun_prop) fun p hp => (hmem p.1 hp.1 p.2 hp.2).2.1).mul
        (hf.comp (by fun_prop) fun p hp => (hmem p.1 hp.1 p.2 hp.2).2.2)).pow 2))
    (fun t ht u hu => (hasDerivAt_innerTerm hN (hmem u hu t ht).1 (hmem u hu t ht).2.1
      (hmem u hu t ht).2.2).differentiableAt.differentiableWithinAt) hu
  have hsub : ∀ f : ℂ → ℂ, ∫ τ : ℝ in -(23 / 200 : ℝ)..23 / 200, f τ =
      23 / 100 * ∫ t : ℝ in (0 : ℝ)..1, f ((23 / 100 * t + -(23 / 200) : ℝ) : ℂ) := fun f => by
    rw [intervalIntegral.integral_comp_mul_add (fun τ : ℝ => f τ) (by norm_num) (-(23 / 200))]
    norm_num
    ring
  have hfun : innerIntegral N = fun u => (N : ℂ) ^ 3 * (23 / 100 *
      ∫ t : ℝ in (0 : ℝ)..1, innerTerm N u ((23 / 100 * t + -(23 / 200) : ℝ) : ℂ)) :=
    funext fun u => by rw [innerIntegral, hsub]
  rw [hfun, hsub]
  refine ((h.const_mul _).const_mul _).congr_deriv ?_
  refine congrArg _ (congrArg _ (intervalIntegral.integral_congr fun t ht => ?_))
  rw [uIcc_of_le zero_le_one] at ht
  exact (hasDerivAt_innerTerm hN (hmem u hu t ht).1 (hmem u hu t ht).2.1 (hmem u hu t ht).2.2).deriv

/-- The exponent is continuous in the difference of the inner colours. -/
theorem continuousOn_innerExponent (hN : 2 ≤ N) (hu : |u.re| ≤ 13 / 50) :
    ContinuousOn (fun τ : ℝ => innerExponent N u τ) (Icc (-(23 / 200)) (23 / 200)) := by
  have hd := (WRT.FigureEightAsymptotics.differentiableOn_factorExponent
    (r := 2 * N) (by omega)).continuousOn
  have hmem : ∀ τ ∈ Icc (-(23 / 200) : ℝ) (23 / 200),
      innerAngle N u + π * τ ∈ angleStrip ∧ innerAngle N u - π * τ ∈ angleStrip := fun τ hτ => by
    obtain ⟨-, -, h1, h2⟩ := angles_mem (τ := (τ : ℂ)) hN hu le_rfl
      (by rw [ofReal_re]; exact abs_le.2 hτ) (by simp)
    exact ⟨angleBox_subset _ h1, angleBox_subset _ h2⟩
  exact continuousOn_const.add (continuousOn_const.mul
    ((hd.comp (by fun_prop) fun τ hτ => (hmem τ hτ).1).add
      (hd.comp (by fun_prop) fun τ hτ => (hmem τ hτ).2)))

/-- **Laplace's method for the inner integral**, along a convergent sequence of outer colours. -/
theorem tendsto_innerIntegral {u : ℕ → ℂ} {u₀ : ℂ} (hu : Tendsto u atTop (𝓝 u₀))
    (h₀ : |u₀.re| < 13 / 50) :
    Tendsto (fun N => innerIntegral N (u N) * cexp (-N * innerRate (u N))) atTop
      (𝓝 (innerLimit u₀)) := by
  have hπ := Real.pi_pos
  have hπC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  have h₀' := abs_lt.1 h₀
  set β₀ : ℂ := π / 4 - π * u₀ / 2 with hβ₀
  have hre : β₀.re = π / 4 - π * u₀.re / 2 := re_angle_sub u₀
  have hβ0 : 23 / 200 * π < β₀.re := by rw [hre]; nlinarith
  have hβ1 : β₀.re + 23 / 200 * π < π / 2 := by rw [hre]; nlinarith
  have hβ2 : β₀.re < π := by linarith
  have hβ3 : 0 < β₀.re := by linarith
  have hb : Tendsto (fun N => (π : ℂ) / 4 - π * u N / 2) atTop (𝓝 β₀) :=
    ((hu.const_mul (π : ℂ)).div_const 2).const_sub _
  have ha : Tendsto (fun N => innerAngle N (u N)) atTop (𝓝 β₀) := by
    simpa [innerAngle] using hb.add (tendsto_const_div_atTop_nhds_zero_nat (π / 4 : ℂ))
  obtain ⟨c, hc, hpair⟩ := exists_re_lobPair_le hβ0 hβ1
  obtain ⟨C, hC⟩ := exists_norm_innerExponent_sub_le (|u₀.im| + 1)
  have hlob := tendsto_mul_lob_sub hβ3 hβ2 hb (π / 4)
  have hcot : 0 < (Complex.cot β₀).re := WRT.FigureEightAsymptotics.re_cot_pos hβ3 (by linarith)
  have hmem : ∀ᶠ N in atTop, |(u N).re| ≤ 13 / 50 ∧ |(u N).im| ≤ |u₀.im| + 1 :=
    (((continuous_re.tendsto _).comp hu).abs.eventually_le_const h₀).and
      (((continuous_im.tendsto _).comp hu).abs.eventually_le_const (lt_add_one _))
  -- the exponent relative to its limit at the centre
  set E : ℕ → ℝ → ℂ := fun N τ =>
    innerExponent N (u N) τ - N * innerRate (u N) - lobDeriv β₀ / 2 with hE
  have hEe : ∀ᶠ N : ℕ in atTop, ∀ τ ∈ Icc (-(23 / 200) : ℝ) (23 / 200),
      ‖E N τ - (N * lobPair (innerAngle N (u N)) ((π * τ : ℝ) : ℂ) / π)‖ ≤
        C / N + ‖2 * (N * (lob (innerAngle N (u N)) - lob (π / 4 - π * u N / 2))) / π -
          lobDeriv β₀ / 2‖ := by
    filter_upwards [hC, hmem] with N hN hm τ hτ
    refine (norm_add_le_of_le (hN (u N) τ hm.1 hm.2 (by simpa using abs_le.2 hτ)
      (by simp; positivity)) le_rfl).trans' (le_of_eq (congrArg _ ?_))
    rw [hE]
    push_cast
    ring
  have herr : Tendsto (fun N : ℕ => C / N +
      ‖2 * (N * (lob (innerAngle N (u N)) - lob (π / 4 - π * u N / 2))) / π -
        lobDeriv β₀ / 2‖) atTop (𝓝 0) := by
    have h1 := ((hlob.const_mul 2).div_const (π : ℂ)).sub_const (lobDeriv β₀ / 2)
    rw [show 2 * (π / 4 * lobDeriv β₀) / π - lobDeriv β₀ / 2 = 0 by field_simp; ring] at h1
    simpa [innerAngle] using (tendsto_const_div_atTop_nhds_zero_nat C).add h1.norm
  -- the Gaussian limit
  have hlim : ∀ s : ℝ, Tendsto (fun N : ℕ => cexp (E N (s / √N))) atTop
      (𝓝 (cexp (-(4 * π * Complex.cot β₀ / 2) * s ^ 2))) := fun s => by
    refine (continuous_exp.tendsto _).comp ?_
    have h1 := (tendsto_mul_lobPair hβ3 hβ2 ha (π * s)).div_const (π : ℂ)
    rw [show -2 * Complex.cot β₀ * ((π * s : ℝ) : ℂ) ^ 2 / π =
      -(4 * π * Complex.cot β₀ / 2) * s ^ 2 by push_cast; field_simp; ring] at h1
    refine h1.congr_dist (squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ herr)
    have hsmall : Tendsto (fun N : ℕ => s / √N) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hEe, hsmall.eventually (Icc_mem_nhds (by norm_num : -(23 / 200) < (0 : ℝ))
      (by norm_num : (0 : ℝ) < 23 / 200))] with N hN hs
    rw [dist_comm, dist_eq_norm]
    refine (le_of_eq ?_).trans (hN _ hs)
    rw [mul_div_assoc π s]
  -- the domination
  have hdom : ∀ᶠ N : ℕ in atTop, ∀ τ ∈ Icc (-(23 / 200) : ℝ) (23 / 200),
      ‖cexp (E N τ)‖ ≤ Real.exp 1 * Real.exp (-(c * π * N * τ ^ 2)) := by
    filter_upwards [hEe, herr.eventually_le_const one_pos, ha.eventually hpair] with N h1 h2 h3 τ hτ
    have h4 := (abs_le.1 ((abs_re_le_norm _).trans ((h1 τ hτ).trans h2))).2
    have h5 := h3 (π * τ) (by constructor <;> nlinarith [hτ.1, hτ.2])
    rw [norm_exp, ← Real.exp_add, Real.exp_le_exp]
    rw [sub_re, div_ofReal_re, ← ofReal_natCast, re_ofReal_mul] at h4
    have h6 : (N : ℝ) * (lobPair (innerAngle N (u N)) ((π * τ : ℝ) : ℂ)).re / π ≤
        N * -(c * (π * τ) ^ 2) / π := by gcongr
    have h7 : (N : ℝ) * -(c * (π * τ) ^ 2) / π = -(c * π * N * τ ^ 2) := by field_simp
    linarith
  have hcont : ∀ᶠ N : ℕ in atTop, ContinuousOn (fun τ => cexp (E N τ))
      (Icc (-(23 / 200)) (23 / 200)) := by
    filter_upwards [hmem, eventually_ge_atTop 2] with N hm hN
    exact (((continuousOn_innerExponent hN hm.1).sub continuousOn_const).sub
      continuousOn_const).cexp
  have hmain := SixJ.tendsto_laplace (β := 4 * π * Complex.cot β₀)
    (by
      rw [show 4 * π * Complex.cot β₀ = ((4 * π : ℝ) : ℂ) * Complex.cot β₀ by push_cast; ring,
        re_ofReal_mul]
      positivity) (by norm_num) (Real.exp_pos 1).le
    (by positivity : 0 < c * π) hcont hdom hlim
  rw [← innerLimit_eq ⟨by linarith, by linarith⟩]
  refine (hmain.const_mul (cexp (lobDeriv β₀ / 2))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hs : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN'
  have hpow : (N : ℂ) ^ 3 * ((√(2 / ((2 * N : ℕ) : ℝ)) : ℝ) : ℂ) ^ 5 = ((√N : ℝ) : ℂ) := by
    have h2 : 2 / ((2 * N : ℕ) : ℝ) = (N : ℝ)⁻¹ := by push_cast; field_simp
    rw [h2, Real.sqrt_inv, ← ofReal_natCast, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul]
    congr 1
    field_simp
    rw [show √(N : ℝ) ^ 6 = (√(N : ℝ) ^ 2) ^ 3 by ring, Real.sq_sqrt hN'.le]
  rw [innerIntegral]
  simp only [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  simp only [innerTerm_eq, hE]
  rw [← mul_assoc ((N : ℂ) ^ 3), hpow, mul_left_comm, ← exp_add, mul_assoc, ← exp_add]
  congr 2
  ring

/-- The even part of the inner integral, doubled. -/
def evenIntegral (N : ℕ) (u : ℂ) : ℂ := innerIntegral N u + innerIntegral N (-u)

/-- The even part is even. -/
theorem evenIntegral_neg (N : ℕ) (u : ℂ) : evenIntegral N (-u) = evenIntegral N u := by
  rw [evenIntegral, evenIntegral, neg_neg, add_comm]

/-- The strip of the outer colour is symmetric. -/
theorem neg_mem_colourStrip (hu : u ∈ colourStrip) : -u ∈ colourStrip := by
  simpa [colourStrip] using hu

/-- The even part is holomorphic in the strip. -/
theorem differentiableOn_evenIntegral (hN : 2 ≤ N) :
    DifferentiableOn ℂ (evenIntegral N) colourStrip := fun _ hu =>
  ((hasDerivAt_innerIntegral hN hu).add ((hasDerivAt_innerIntegral hN
    (neg_mem_colourStrip hu)).comp _ (hasDerivAt_neg _))).differentiableAt.differentiableWithinAt

/-- The limit is continuous. -/
theorem continuousOn_innerLimit : ContinuousOn innerLimit colourStrip := fun u hu => by
  have hπ := Real.pi_pos
  have hu' := abs_lt.1 (show |u.re| < 13 / 50 from hu)
  obtain ⟨h1, h2⟩ := re_angle_mem (u := u) ⟨by linarith, by linarith⟩
  have hc1 := (WRT.FigureEightAsymptotics.hasDerivAt_lobDeriv h1.1
    (by linarith [h1.2])).continuousAt
  have hc2 := (WRT.FigureEightAsymptotics.hasDerivAt_lobDeriv h2.1
    (by linarith [h2.2])).continuousAt
  exact ((((hc1.comp (f := fun u : ℂ => (π : ℂ) / 4 + π * u / 2) (by fun_prop)).add
    (hc2.comp (f := fun u : ℂ => (π : ℂ) / 4 - π * u / 2) (by fun_prop))).div_const 4).cexp.mul
      continuousAt_const).continuousWithinAt

/-- **The asymptotics of the even integral**, locally uniformly in the outer colour. -/
theorem tendstoLocallyUniformlyOn_evenIntegral :
    TendstoLocallyUniformlyOn (fun N u => evenIntegral N u * cexp (-N * innerRate u))
      (fun u => 2 * innerLimit u) atTop colourStrip := by
  refine tendstoLocallyUniformlyOn_of_forall_seq (continuousOn_const.mul continuousOn_innerLimit)
    fun u hu v hv => ?_
  have h1 := tendsto_innerIntegral hv hu
  have h2 := tendsto_innerIntegral hv.neg (neg_mem_colourStrip hu)
  simp only [innerRate_neg, innerLimit_neg] at h2
  have := h1.add h2
  rw [← two_mul] at this
  refine this.congr fun N => ?_
  rw [evenIntegral, add_mul]

end KashaevVolumeConjecture.TwistKnots
