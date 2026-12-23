import Canon.VolumeConjecture.KashaevExpansion.Proofs.Analysis.LevelDilog
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The expansion of Faddeev's quantum dilogarithm in inverse powers of the level

Faddeev's integral of real level `L ≥ 1` is `L` times the classical dilogarithm plus a series in
the inverse powers of `L`, with coefficients holomorphic on the strip `0 < Re t < 1`: each is the
integral with a power of the contour variable in the weight, times a Taylor coefficient of
`w / sinh w`.  The remainder of every order is uniform on closed strips inside this one.

## Main definitions

* `VolumeConjecture.Expansion.dilogCoeff i`: the coefficient of `N⁻ⁱ`.

## Main results

* `VolumeConjecture.Expansion.differentiableOn_dilogCoeff`: the coefficients are holomorphic.
* `VolumeConjecture.Expansion.exists_norm_levelDilog_sub_sum_le`: the expansion with uniform
  remainder.
* `VolumeConjecture.Expansion.exists_norm_qdilog_sub_sum_le`: the same at a natural level.
-/

noncomputable section

open Complex MeasureTheory Filter Topology Asymptotics Set Canon.QuantumDilog

namespace VolumeConjecture.Expansion

/-- The function `w / sinh w`, with the value `1` at the origin. -/
def sinhFactor (w : ℂ) : ℂ := (dslope sinh 0 w)⁻¹

/-- The Taylor coefficient of `w / sinh w` at the origin. -/
def sinhCoeff (i : ℕ) : ℂ := iteratedDeriv i sinhFactor 0 / i.factorial

/-- The weight of the classical dilogarithm times a power of the contour variable. -/
def powerWeight (i : ℕ) (s : ℝ) : ℂ := contour s ^ i * dilogWeight s

/-- The coefficient of `N⁻ⁱ` in the expansion of the quantum dilogarithm. -/
def dilogCoeff (i : ℕ) (t : ℂ) : ℂ := sinhCoeff (i + 1) * sechIntegral (powerWeight (i + 1)) t

theorem sinhFactor_zero : sinhFactor 0 = 1 := by
  simp [sinhFactor]

theorem sinhFactor_of_ne {w : ℂ} (hw : w ≠ 0) : sinhFactor w = w / sinh w := by
  rw [sinhFactor, dslope_of_ne _ hw, slope_def_field]
  simp

theorem sinhFactor_neg (w : ℂ) : sinhFactor (-w) = sinhFactor w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · rw [sinhFactor_of_ne hw, sinhFactor_of_ne (neg_ne_zero.2 hw), sinh_neg, neg_div_neg_eq]

/-- The function `w / sinh w` is analytic at the origin. -/
theorem analyticAt_sinhFactor : AnalyticAt ℂ sinhFactor 0 := by
  have h : DifferentiableOn ℂ (dslope sinh 0) univ :=
    (differentiableOn_dslope univ_mem).2 differentiable_sinh.differentiableOn
  exact (h.analyticAt univ_mem).inv (by simp)

theorem sinhCoeff_zero : sinhCoeff 0 = 1 := by
  simp [sinhCoeff, sinhFactor_zero]

/-- An even function has no linear Taylor coefficient. -/
theorem sinhCoeff_one : sinhCoeff 1 = 0 := by
  have h : deriv (fun w => sinhFactor (-w)) 0 = deriv sinhFactor 0 := by
    simp only [sinhFactor_neg]
  rw [deriv_comp_neg, neg_zero, neg_eq_iff_add_eq_zero, add_self_eq_zero] at h
  simp [sinhCoeff, h]

/-- The coefficient of `N⁰` is zero. -/
theorem dilogCoeff_zero (t : ℂ) : dilogCoeff 0 t = 0 := by
  simp [dilogCoeff, sinhCoeff_one]

/-- On the strip `|Im w| ≤ π / 2` the hyperbolic sine is at least `(2 / π) |w|`. -/
theorem le_norm_sinh {w : ℂ} (hw : |w.im| ≤ Real.pi / 2) :
    2 / Real.pi * ‖w‖ ≤ ‖sinh w‖ := by
  have hp : 2 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).2 Real.two_le_pi
  have hp0 : (0 : ℝ) ≤ 2 / Real.pi := by positivity
  have hre : |w.re| ≤ |Real.sinh w.re| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.2 (abs_nonneg _)
  have e : ‖sinh w‖ ^ 2 = Real.sinh w.re ^ 2 + Real.sin w.im ^ 2 := by
    conv_lhs => rw [← re_add_im w]
    rw [sinh_add, sinh_mul_I, cosh_mul_I, Complex.sq_norm, normSq_apply]
    simp [← ofReal_sin, ← ofReal_cos, ← ofReal_sinh, ← ofReal_cosh]
    linear_combination (Real.sin w.im ^ 2) * Real.cosh_sq w.re +
      (Real.sinh w.re ^ 2) * Real.sin_sq_add_cos_sq w.im
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [e, mul_pow, Complex.sq_norm, normSq_apply]
  have h1 := pow_le_pow_left₀ (abs_nonneg _) hre 2
  have h2 := pow_le_pow_left₀ (by positivity) (Real.mul_abs_le_abs_sin hw) 2
  rw [sq_abs, sq_abs] at h1
  rw [mul_pow, sq_abs, sq_abs] at h2
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hp0 hp) (sq_nonneg w.re)]

/-- The Taylor polynomials approximate `w / sinh w` on the whole strip `|Im w| ≤ π / 2`. -/
theorem exists_norm_sinhFactor_sub_sum_le (n : ℕ) :
    ∃ C : ℝ, ∀ w : ℂ, |w.im| ≤ Real.pi / 2 →
      ‖sinhFactor w - ∑ i ∈ Finset.range n, sinhCoeff i * w ^ i‖ ≤ C * ‖w‖ ^ n := by
  obtain ⟨c, hc⟩ := (analyticAt_sinhFactor.hasFPowerSeriesAt.isBigO_sub_partialSum_pow n).bound
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hc
  refine ⟨max c (Real.pi / 2 / r ^ n + ∑ i ∈ Finset.range n, ‖sinhCoeff i‖ * r ^ i / r ^ n),
    fun w hw => ?_⟩
  rcases lt_or_ge ‖w‖ r with h | h
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    simpa [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.ofScalars, sinhCoeff,
      zero_add, mul_comm] using hr' (y := w) (by simpa [dist_eq_norm] using h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  have hw0 : w ≠ 0 := norm_pos_iff.1 (hr.trans_le h)
  have hs := le_norm_sinh hw
  have hone : 1 ≤ ‖w‖ / r := (one_le_div hr).2 h
  rw [add_mul, Finset.sum_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · have h2 : ‖sinhFactor w‖ ≤ Real.pi / 2 := by
      rw [sinhFactor_of_ne hw0, norm_div, div_le_iff₀
        ((mul_pos (by positivity) (norm_pos_iff.2 hw0)).trans_le hs)]
      calc ‖w‖ = Real.pi / 2 * (2 / Real.pi * ‖w‖) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
    refine h2.trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h n) (by positivity)
  · refine norm_sum_le_of_le _ fun i hi => ?_
    rw [norm_mul, norm_pow, mul_div_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range.1 hi).le
    rw [pow_add, pow_add]
    calc ‖w‖ ^ i * (r ^ i * r ^ k) ≤ ‖w‖ ^ i * (r ^ i * ‖w‖ ^ k) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le h k) (by positivity)) (by positivity)
      _ = _ := by ring

/-- A weight of exponential growth at most `η` times the hyperbolic secant. -/
theorem exists_norm_powerWeight_le (i : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, ∀ s, ‖powerWeight i s‖ ≤ C * Real.exp (η * |s|) / Real.cosh s := by
  refine ⟨(i.factorial : ℝ) * Real.exp (2 * η) / η ^ i, fun s => ?_⟩
  have h1 : ‖contour s‖ ^ i ≤
      (i.factorial : ℝ) * Real.exp (2 * η) / η ^ i * Real.exp (η * |s|) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_contour_le s) i).trans ?_
    have := Real.pow_div_factorial_le_exp (x := η * (|s| + 2)) (by positivity) i
    rw [div_le_iff₀ (by positivity), mul_pow, mul_add, Real.exp_add, mul_comm η 2] at this
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [powerWeight, norm_mul, norm_pow]
  refine (mul_le_mul h1 (dilogWeight_props.2 s) (norm_nonneg _)
    ((by positivity : (0 : ℝ) ≤ _))).trans (le_of_eq ?_)
  ring

theorem continuous_powerWeight (i : ℕ) : Continuous (powerWeight i) :=
  (by unfold contour; fun_prop : Continuous fun s => contour s ^ i).mul dilogWeight_props.1

/-- On a closed strip the integrand with a power weight decays exponentially. -/
theorem exists_norm_integrand_powerWeight_le (i : ℕ) {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ M : ℝ, ∀ t : ℂ, δ ≤ t.re → t.re ≤ 1 - δ → -B ≤ t.im → ∀ s,
      ‖exp ((2 * t - 1) * contour s) * powerWeight i s‖ ≤ M * Real.exp (-(δ * |s|)) := by
  obtain ⟨C, hC⟩ := exists_norm_powerWeight_le i hδ
  refine ⟨2 * C * Real.exp (Real.pi * B), fun t h1 h2 h3 s => ?_⟩
  have hb : ∀ r, ‖powerWeight i r * (Real.exp (-(δ * |r|)) : ℝ)‖ ≤ C / Real.cosh r := fun r => by
    rw [norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_neg,
      ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact (hC r).trans (le_of_eq (by ring))
  have h := norm_integrand_le hb h1 h2 h3 s
  rw [← mul_assoc, norm_mul, norm_real, Real.norm_eq_abs, Real.abs_exp, Real.exp_neg,
    ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h
  refine h.trans (le_of_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

/-- The integral with a power weight converges on the strip. -/
theorem integrable_powerWeight (i : ℕ) {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    Integrable fun s : ℝ => exp ((2 * t - 1) * contour s) * powerWeight i s := by
  obtain ⟨M, hM⟩ := exists_norm_integrand_powerWeight_le i
    (lt_min ht (sub_pos.2 ht')) |t.im|
  refine ((integrable_exp_neg_mul_abs (lt_min ht (sub_pos.2 ht'))).const_mul M).mono'
    (Continuous.aestronglyMeasurable (Continuous.mul (by unfold contour; fun_prop)
      (continuous_powerWeight i))) (Eventually.of_forall fun s => ?_)
  exact hM t (min_le_left _ _) (by linarith [min_le_right t.re (1 - t.re)]) (neg_abs_le _) s

/-- Differentiation of the integral raises the power of the weight. -/
theorem hasDerivAt_sechIntegral_powerWeight (i : ℕ) {t : ℂ} (ht : 0 < t.re) (ht' : t.re < 1) :
    HasDerivAt (sechIntegral (powerWeight i)) (2 * sechIntegral (powerWeight (i + 1)) t) t := by
  have hmin : 0 < min t.re (1 - t.re) / 2 := half_pos (lt_min ht (sub_pos.2 ht'))
  obtain ⟨M, hM⟩ := exists_norm_integrand_powerWeight_le (i + 1) hmin
    (|t.im| + min t.re (1 - t.re) / 2)
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z s => exp ((2 * z - 1) * contour s) * powerWeight i s)
    (F' := fun z s => 2 * (exp ((2 * z - 1) * contour s) * powerWeight (i + 1) s))
    (bound := fun s => 2 * (M * Real.exp (-(min t.re (1 - t.re) / 2 * |s|))))
    (Metric.ball_mem_nhds t hmin)
    (Eventually.of_forall fun z => Continuous.aestronglyMeasurable
      (Continuous.mul (by unfold contour; fun_prop) (continuous_powerWeight i)))
    (integrable_powerWeight i ht ht')
    (Continuous.aestronglyMeasurable (continuous_const.mul
      (Continuous.mul (by unfold contour; fun_prop) (continuous_powerWeight _))))
    (Eventually.of_forall fun s z hz => ?_)
    (((integrable_exp_neg_mul_abs hmin).const_mul M).const_mul 2)
    (Eventually.of_forall fun s z _ => ?_)
  · rw [integral_const_mul] at h
    exact h.2
  · rw [Metric.mem_ball, dist_eq_norm] at hz
    have hr := abs_le.1 ((Complex.abs_re_le_norm (z - t)).trans hz.le)
    have hi := abs_le.1 ((Complex.abs_im_le_norm (z - t)).trans hz.le)
    rw [sub_re] at hr
    rw [sub_im] at hi
    rw [norm_mul, Complex.norm_two]
    refine mul_le_mul_of_nonneg_left (hM z ?_ ?_ ?_ s) zero_le_two
    · linarith [hr.1, min_le_left t.re (1 - t.re)]
    · linarith [hr.2, min_le_right t.re (1 - t.re)]
    · linarith [hi.1, neg_abs_le t.im]
  · refine (((((hasDerivAt_id z).const_mul (2 : ℂ)).sub_const 1).mul_const
      (contour s)).cexp.mul_const _).congr_deriv ?_
    simp only [id, powerWeight, pow_succ]
    ring

/-- The coefficients of the expansion are holomorphic on the strip. -/
theorem differentiableOn_dilogCoeff (i : ℕ) :
    DifferentiableOn ℂ (dilogCoeff i) {t : ℂ | 0 < t.re ∧ t.re < 1} := fun _ ht =>
  ((hasDerivAt_sechIntegral_powerWeight (i + 1) ht.1 ht.2).const_mul
    _).differentiableAt.differentiableWithinAt

/-- Faddeev's integral of real level `L ≥ 1` is `L` times the dilogarithm plus a series in `L⁻¹`,
with a remainder of every order uniform on closed strips. -/
theorem exists_norm_levelDilog_sub_sum_le {δ : ℝ} (hδ : 0 < δ) (B : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ L : ℝ, 1 ≤ L → ∀ t : ℂ, δ ≤ t.re → t.re ≤ 1 - δ → -B ≤ t.im →
      ‖levelDilog L t - L * dilog t - ∑ i ∈ Finset.range (n + 1), dilogCoeff i t / (L : ℂ) ^ i‖ ≤
        C / L ^ (n + 1) := by
  obtain ⟨K, hK⟩ := exists_norm_sinhFactor_sub_sum_le (n + 2)
  obtain ⟨M, hM⟩ := exists_norm_integrand_powerWeight_le (n + 2) hδ B
  refine ⟨∫ s : ℝ, K * (M * Real.exp (-(δ * |s|))), fun L hL t h1 h2 h3 => ?_⟩
  have ht : 0 < t.re := hδ.trans_le h1
  have ht' : t.re < 1 := by linarith
  have hL' : (0 : ℝ) < L := zero_lt_one.trans_le hL
  have hLC : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL'.ne'
  have hpoint : ∀ s : ℝ, levelWeight L s = (L : ℂ) * (sinhFactor (contour s / L) * dilogWeight s) :=
      fun s => by
    have hs : sinh (contour s / L) ≠ 0 := sinh_contour_div_ne_zero hL s
    have hx := contour_ne_zero s
    rw [sinhFactor_of_ne (div_ne_zero hx hLC), levelWeight, dilogWeight]
    field_simp
  have hsum : (L : ℂ) * dilog t + ∑ i ∈ Finset.range (n + 1), dilogCoeff i t / (L : ℂ) ^ i =
      ∫ s : ℝ, ∑ i ∈ Finset.range (n + 2), (L : ℂ) * (sinhCoeff i / (L : ℂ) ^ i) *
        (exp ((2 * t - 1) * contour s) * powerWeight i s) := by
    rw [integral_finsetSum _ fun i _ => (integrable_powerWeight i ht ht').const_mul _,
      Finset.sum_range_succ' _ (n + 1), add_comm]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) ?_
    · rw [integral_const_mul, dilogCoeff, sechIntegral, pow_succ']
      field_simp
    · rw [integral_const_mul, sinhCoeff_zero, dilog, sechIntegral, pow_zero, div_one, mul_one]
      simp [powerWeight]
  obtain ⟨hw, hb⟩ := levelWeight_props hL
  rw [sub_sub, hsum, levelDilog, sechIntegral, ← integral_sub (integrable_integrand hw hb ht ht')
    (integrable_finsetSum _ fun i _ => (integrable_powerWeight i ht ht').const_mul _),
    ← integral_div]
  refine norm_integral_le_of_norm_le ((((integrable_exp_neg_mul_abs hδ).const_mul M).const_mul
    K).div_const _) (Eventually.of_forall fun s => ?_)
  have him : |(contour s / L).im| ≤ Real.pi / 2 := by
    rw [Complex.div_ofReal_im, abs_div, abs_of_pos hL']
    refine (div_le_self (abs_nonneg _) hL).trans (le_of_eq ?_)
    simp [contour, abs_of_pos (half_pos Real.pi_pos)]
  have hk := hK _ him
  rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hL', div_pow, ← mul_div_assoc] at hk
  have e : exp ((2 * t - 1) * contour s) * levelWeight L s -
      ∑ i ∈ Finset.range (n + 2), (L : ℂ) * (sinhCoeff i / (L : ℂ) ^ i) *
        (exp ((2 * t - 1) * contour s) * powerWeight i s) =
      (L : ℂ) * (sinhFactor (contour s / L) -
          ∑ i ∈ Finset.range (n + 2), sinhCoeff i * (contour s / L) ^ i) *
        (exp ((2 * t - 1) * contour s) * dilogWeight s) := by
    rw [hpoint]
    conv_rhs =>
      rw [mul_sub (L : ℂ), sub_mul _ _ (_ * dilogWeight s), Finset.mul_sum, Finset.sum_mul]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [powerWeight, div_pow]
      ring
  rw [e, norm_mul, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hL']
  have hm := hM t h1 h2 h3 s
  rw [powerWeight, mul_left_comm, norm_mul, norm_pow] at hm
  have hK0 : 0 ≤ K := by
    have h := hK 1 (by simp; positivity)
    exact (norm_nonneg _).trans (by simpa using h)
  calc L * ‖sinhFactor (contour s / L) -
          ∑ i ∈ Finset.range (n + 2), sinhCoeff i * (contour s / L) ^ i‖ *
        ‖exp ((2 * t - 1) * contour s) * dilogWeight s‖
      ≤ L * (K * ‖contour s‖ ^ (n + 2) / L ^ (n + 2)) *
        ‖exp ((2 * t - 1) * contour s) * dilogWeight s‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk hL'.le) (norm_nonneg _)
    _ = K * (‖contour s‖ ^ (n + 2) * ‖exp ((2 * t - 1) * contour s) * dilogWeight s‖) /
        L ^ (n + 1) := by
        rw [pow_succ' L (n + 1)]
        field_simp
    _ ≤ _ := by gcongr

/-- Faddeev's integral is `N` times the dilogarithm plus a series in `N⁻¹`, with a remainder of
every order uniform on closed strips. -/
theorem exists_norm_qdilog_sub_sum_le {δ : ℝ} (hδ : 0 < δ) (B : ℝ) (n : ℕ) :
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ t : ℂ, δ ≤ t.re → t.re ≤ 1 - δ → -B ≤ t.im →
      ‖qdilog N t - N * dilog t - ∑ i ∈ Finset.range (n + 1), dilogCoeff i t / (N : ℂ) ^ i‖ ≤
        C / (N : ℝ) ^ (n + 1) := by
  obtain ⟨C, hC⟩ := exists_norm_levelDilog_sub_sum_le hδ B n
  refine ⟨C, fun N hN t h1 h2 h3 => ?_⟩
  simpa [levelDilog_natCast] using hC N (Nat.one_le_cast.2 hN) t h1 h2 h3

end VolumeConjecture.Expansion

end
