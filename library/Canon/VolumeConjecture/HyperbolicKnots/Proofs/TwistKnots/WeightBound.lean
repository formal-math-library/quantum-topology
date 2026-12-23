import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.InnerTerm
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.SineTails

/-!
# The interpolated weights away from the saddle

For a real outer colour the interpolated weights grow in the imaginary direction of the difference
of the inner colours at most like `exp (2 π N |y|)`.  So on the boundary of a rectangle about the
saddle the weights times `exp (-2 π N |y|)` are at most `exp (N tailRate)`.

## Main results

* `KashaevVolumeConjecture.TwistKnots.exists_norm_innerTerm_le`
-/

noncomputable section

open Complex Set Filter Topology Hyperbolic
open WRT.FigureEightAsymptotics (factorExponent lob height)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

/-- The real part of the exponent of a factor. -/
theorem exists_re_factorExponent_le (M : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ α ∈ angleBox M, (factorExponent (2 * N) α).re ≤ N / (2 * π) * height α.re α.im + C := by
  obtain ⟨C, hC⟩ := exists_norm_factorExponent_sub_le (isCompact_angleBox M) (angleBox_subset _)
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hN hN1 α hα
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have h := (re_le_norm _).trans (hN α hα)
  have hs := angleBox_subset _ hα
  have h2 : ((N : ℂ) * lob α / (2 * π)).re = N / (2 * π) * height α.re α.im := by
    rw [← WRT.FigureEightAsymptotics.re_lob hs.1 hs.2,
      show (N : ℂ) * lob α / (2 * π) = ((N / (2 * π) : ℝ) : ℂ) * lob α by push_cast; ring,
      re_ofReal_mul]
  have h3 : C / N ≤ |C| := (div_le_div_of_nonneg_right (le_abs_self C) (by linarith)).trans
    (div_le_self (abs_nonneg C) hN')
  rw [sub_re, h2] at h
  linarith

/-- The imaginary direction of the two inner factors. -/
theorem height_pair_le {a t : ℝ} (ht : |t| ≤ a) (ha : a + |t| ≤ π / 2) (s : ℝ) :
    height (a + t) s + height (a - t) (-s) ≤
      2 * (lobachevsky (a + t) + lobachevsky (a - t)) + 2 * (π - 2 * a) * |s| := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  obtain ⟨h3, h4⟩ := abs_le.1 (le_refl |t|)
  have h5 := (abs_le.1 (WRT.FigureEightAsymptotics.abs_height_sub_le (x := a + t)
    ⟨by linarith, by linarith⟩ s 0)).2
  have h6 := (abs_le.1 (WRT.FigureEightAsymptotics.abs_height_sub_le (x := a - t)
    ⟨by linarith, by linarith⟩ (-s) 0)).2
  rw [WRT.FigureEightAsymptotics.height_zero_right, sub_zero] at h5 h6
  rw [abs_neg] at h6
  linarith

/-- The energy of a boundary point, with a small error. -/
theorem energy_le_tailRate {a t y : ℝ} (ha : π / 8 ≤ a) (ha' : a ≤ π / 2) (ht : |π * t| ≤ a)
    (h : 57 / 500 ≤ |t| ∨ |y| = 1) :
    (2 * (lobachevsky (a + π * t) + lobachevsky (a - π * t)) - lobachevsky (2 * a)) / π + 1 / 2000 -
      4 * a * |y| ≤ tailRate := by
  have hπ := Real.pi_gt_three
  have ha0 : 0 < a := by linarith
  rcases h with h | h
  · have h5 := div_le_div_of_nonneg_right (energy_le_of_far (a := a) (t := π * t) ha0 ha' ht
      (Or.inr (by
        rw [abs_mul, abs_of_pos Real.pi_pos]
        linarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]))) Real.pi_pos.le
    rw [sub_div _ (71 / 1000 * π), mul_div_cancel_right₀ _ Real.pi_ne_zero] at h5
    have h7 : 0 ≤ 4 * a * |y| := by positivity
    rw [tailRate]
    linarith
  · have hcot : 0 ≤ (π * t) ^ 2 * (Real.cos a / Real.sin a) :=
      mul_nonneg (sq_nonneg _) (div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, ha'⟩)
        (Real.sin_nonneg_of_nonneg_of_le_pi ha0.le (by linarith)))
    have h5 := div_le_div_of_nonneg_right ((energy_le (a := a) (t := π * t) ha0 ha' ht).trans
      (by linarith [sq_nonneg (a - π / 4)] : _ ≤ 4 * lobachevsky (π / 4))) Real.pi_pos.le
    rw [h, tailRate]
    linarith

/-- The values of Lobachevsky's function at points at distance `O(1 / N)`. -/
theorem eventually_abs_lobachevsky_sub_lt {ε : ℝ} (hε : 0 < ε) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ x ∈ Icc 0 π, x - c / N ∈ Icc 0 π →
      |lobachevsky (x - c / N) - lobachevsky x| < ε := by
  obtain ⟨δ, hδ, hΛ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := π)).uniformContinuousOn_of_continuous
      lobachevsky_continuous.continuousOn) ε hε
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat c).abs
  rw [abs_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hδ] with N hN x hx hx'
  refine hΛ _ hx' _ hx ?_
  rwa [Real.dist_eq, show x - c / N - x = -(c / N) by ring, abs_neg]

/-- **The interpolated weights away from the saddle.** -/
theorem exists_norm_innerTerm_le : ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ u t y : ℝ, |u| ≤ 1 / 4 →
    |t| ≤ 23 / 200 → |y| ≤ 1 → (57 / 500 ≤ |t| ∨ |y| = 1) →
      ‖innerTerm N u (t + y * I)‖ * Real.exp (-(2 * π * N * |y|)) ≤
        C * Real.exp (N * tailRate) := by
  have hπ := Real.pi_pos
  obtain ⟨C, hC0, hC⟩ := exists_re_factorExponent_le (2 * π * 1)
  refine ⟨Real.exp (5 * C), Real.exp_pos _, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 100,
    eventually_abs_lobachevsky_sub_lt (ε := π / 2000) (by positivity) (π / 2)] with
    N hN hN100 hΛ u t y hu ht hy hfar
  have hN2 : 2 ≤ N := by omega
  have hN' : (100 : ℝ) ≤ N := by exact_mod_cast hN100
  obtain ⟨m0, -, m2, m3⟩ := angles_mem (M := 1) (u := u) (τ := t + y * I) hN2
    (by rw [ofReal_re]; linarith) (by simp) (by simpa using ht) (by simpa using hy)
  set a : ℝ := π / 4 - π * u / 2 + π / 4 / N with ha
  have hangle : innerAngle N u = a := by rw [innerAngle, ha]; push_cast; rfl
  have e4 : (innerExponent N u (t + y * I)).re = (factorExponent (2 * N) (π / 2 + π * u)).re +
      2 * ((factorExponent (2 * N) (innerAngle N u + π * (t + y * I))).re +
        (factorExponent (2 * N) (innerAngle N u - π * (t + y * I))).re) := by
    rw [innerExponent]
    simp
  have e0 := hN _ m0
  have e2 := hN _ m2
  have e3 := hN _ m3
  rw [show ((π : ℂ) / 2 + π * u).re = π / 2 + π * u by simp,
    show ((π : ℂ) / 2 + π * u).im = 0 by simp,
    WRT.FigureEightAsymptotics.height_zero_right] at e0
  rw [hangle, show ((a : ℂ) + π * (t + y * I)).re = a + π * t by simp,
    show ((a : ℂ) + π * (t + y * I)).im = π * y by simp] at e2
  rw [hangle, show ((a : ℂ) - π * (t + y * I)).re = a - π * t by simp,
    show ((a : ℂ) - π * (t + y * I)).im = -(π * y) by simp] at e3
  rw [hangle] at e4
  clear hN m0 m2 m3 hangle hC
  -- the range of the angles
  have hs0 : 0 < π / 4 / (N : ℝ) := by positivity
  have hs1 : π / 4 / (N : ℝ) ≤ π / 4 / 100 := by gcongr
  have hu0 := abs_le.1 ((abs_mul π u).trans_le
    (mul_le_mul_of_nonneg_left hu (abs_nonneg π)))
  have ht0 : |π * t| ≤ π * (23 / 200) := by
    rw [abs_mul, abs_of_pos hπ]
    exact mul_le_mul_of_nonneg_left ht hπ.le
  rw [abs_of_pos hπ] at hu0
  have ha0 : π / 8 ≤ a := by linarith
  have ha1 : a + |π * t| ≤ π / 2 := by linarith
  have ha2 : a ≤ π / 2 := by linarith [abs_nonneg (π * t)]
  have hat : |π * t| ≤ a := by linarith
  have h2 := height_pair_le hat ha1 (π * y)
  -- the shift of the outer colour
  have h4 : lobachevsky (π / 2 + π * u) ≤ -lobachevsky (2 * a) + π / 2000 := by
    have e : 2 * a - π / 2 / N = π / 2 - π * u := by rw [ha]; ring
    have h := hΛ (2 * a) ⟨by linarith, by linarith⟩ (by rw [e]; constructor <;> linarith)
    rw [e] at h
    rw [show π / 2 + π * u = π - (π / 2 - π * u) by ring, lobachevsky_pi_sub]
    linarith [(abs_lt.1 h).1]
  have h5 := energy_le_tailRate ha0 ha2 hat hfar
  -- the sum of the exponents
  have hexp : (innerExponent N u (t + y * I)).re ≤ 5 * C + N * tailRate + 2 * π * N * |y| := by
    have e5 : 2 * lobachevsky (π / 2 + π * u) + 2 * (height (a + π * t) (π * y) +
        height (a - π * t) (-(π * y))) ≤ 2 * π * (tailRate + 2 * π * |y|) := by
      have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 2 * π)
      rw [mul_sub, mul_add, mul_assoc 2 π, mul_div_cancel₀ _ hπ.ne'] at h6
      rw [abs_mul, abs_of_pos hπ] at h2
      linarith
    have e6 := mul_le_mul_of_nonneg_left e5 (by positivity : 0 ≤ (N : ℝ) / (2 * π))
    rw [← mul_assoc ((N : ℝ) / (2 * π)), div_mul_cancel₀ _ (by positivity)] at e6
    rw [e4]
    linarith
  have hnorm : ‖innerTerm N u (t + y * I)‖ ≤ Real.exp (innerExponent N u (t + y * I)).re := by
    rw [innerTerm_eq, norm_mul, norm_exp, norm_pow, norm_real]
    refine mul_le_of_le_one_left (Real.exp_pos _).le (pow_le_one₀ (norm_nonneg _) ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    refine Real.sqrt_le_one.2 ?_
    push_cast
    rw [div_le_one (by linarith)]
    linarith
  refine (mul_le_mul_of_nonneg_right hnorm (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  linarith

end KashaevVolumeConjecture.TwistKnots
