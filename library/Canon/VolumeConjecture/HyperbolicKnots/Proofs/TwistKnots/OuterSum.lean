import Canon.Lemmas.TwistKnots.DoubleKernel
import Canon.Lemmas.TwistKnots.LocallyUniformBound
import Canon.Lemmas.TwistKnots.SaddleSegment
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Landscape

/-!
# The sum over the outer colour of the twist knots

The invariant is a sum over one colour of the derivative of `sin (2 π u) exp (i π B N u² / 2) R u`,
where `R` is the sum over the other colour.  If `R` has the exponential rate `innerRate`, uniformly
over a strip, then the sum has the exponential rate of the saddle of the potential, the power
`N ^ (3/2)`, and a leading coefficient different from zero.

## Main results

* `KashaevVolumeConjecture.TwistKnots.exists_tendsto_sum_deriv`
-/

noncomputable section

open Complex Filter Topology Set MeasureTheory
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {B : ℝ} {u₀ : ℂ}

/-- The saddle lies over `(0, 2 / B)`. -/
theorem IsSaddle.re_lt (h : IsSaddle B u₀) (hB : 0 < B) : u₀.re < 2 / B := by
  have hπ := Real.pi_pos
  obtain ⟨h1, h2⟩ := re_angle_mem h.re_mem_strip
  have hy := mul_neg_of_pos_of_neg hπ h.im_neg
  have h3 := (WRT.FigureEightAsymptotics.im_lobDeriv_pos_iff h1.1 h1.2).2
    (by rw [im_angle_add]; linarith)
  have h4 := not_lt.1 fun h5 => not_lt.2 (neg_nonneg.2 (by linarith : π * u₀.im / 2 ≤ 0))
    (im_angle_sub u₀ ▸ (WRT.FigureEightAsymptotics.im_lobDeriv_pos_iff h2.1 h2.2).1 h5)
  have hd := congrArg Complex.im h.deriv_eq
  simp only [potentialDeriv, sub_im, add_im, div_ofNat_im, mul_im, mul_re, I_re, I_im, ofReal_re,
    ofReal_im, re_ofNat, im_ofNat, zero_im, mul_zero, zero_mul, sub_zero, mul_one, one_mul,
    add_zero, zero_add] at hd
  rw [lt_div_iff₀ hB]
  have : π * (u₀.re * B) < π * 2 := by linarith
  exact lt_of_mul_lt_mul_left this hπ.le

/-- The saddle lies over `(0, 1/4)`. -/
theorem IsSaddle.re_lt_quarter (h : IsSaddle B u₀) (hB : 8 < B) : u₀.re < 1 / 4 :=
  (h.re_lt (by linarith)).trans (by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith)

/-- At `± 1/4` on the real axis the level is below the saddle. -/
theorem IsSaddle.level_zero_lt (h : IsSaddle B u₀) (hB : 8 < B) {x : ℝ}
    (hx : x = 1 / 4 ∨ x = -(1 / 4)) : level B x 0 < (potential B u₀).re := by
  have hπ := Real.pi_pos
  have hB0 : 0 < B := by linarith
  have hc0 : 0 < 2 / B := by positivity
  have hc : 2 / B < 1 / 4 := by rw [div_lt_div_iff₀ hB0 (by norm_num)]; linarith
  have hcm : 2 / B ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
  have heven : ∀ x, level B (-x) 0 = level B x 0 := fun x => by
    rw [level, level]
    ring_nf
  -- towards the centre the level increases
  have h1 : level B x 0 < level B (2 / B) 0 := by
    have h := (strictConcaveOn_level B 0).lt_on_openSegment (x := -(1 / 4)) (y := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (z := 2 / B) (by
        rw [openSegment_eq_Ioo (by norm_num)]
        exact ⟨by linarith, hc⟩)
    rw [heven, min_self] at h
    rcases hx with rfl | rfl
    · exact h
    · rwa [heven]
  -- on this vertical line the level is least on the real axis
  have h2 : level B (2 / B) 0 ≤ level B (2 / B) u₀.im := by
    have ha : π / 4 + π * (2 / B) / 2 ∈ Icc 0 π := by constructor <;> nlinarith
    have hb : π / 4 - π * (2 / B) / 2 ∈ Icc 0 π := by constructor <;> nlinarith
    have he : level B (2 / B) (-u₀.im) = level B (2 / B) u₀.im := by
      rw [level, level, show π * -u₀.im / 2 = -(π * u₀.im / 2) by ring,
        WRT.FigureEightAsymptotics.height_neg ha, WRT.FigureEightAsymptotics.height_neg hb]
      field_simp
      ring
    have h3 := (convexOn_level B hcm).2 (mem_univ u₀.im) (mem_univ (-u₀.im))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul, he] at h3
    rw [show 1 / 2 * u₀.im + 1 / 2 * -u₀.im = 0 by ring] at h3
    linarith
  exact h1.trans (h2.trans_lt (h.level_lt hcm (h.re_lt hB0).ne'))

/-- The level depends continuously on the horizontal coordinate. -/
theorem continuousAt_level {x : ℝ} (hx : x ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (y : ℝ) :
    ContinuousAt (fun x => level B x y) x := by
  have h1 : ContinuousAt (fun x : ℝ => (potential B (x + y * I)).re) x := by
    refine continuous_re.continuousAt.comp (ContinuousAt.comp (g := potential B)
      (f := fun x : ℝ => (x : ℂ) + y * I)
      (hasDerivAt_potential (by simpa using hx)).continuousAt ?_)
    fun_prop
  refine h1.congr ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  have := re_potential (B := B) (u := t + y * I) (by simpa using ht)
  simpa using this

/-- Near `± 1/4` the level stays below the saddle, from the real axis to the height of the
saddle. -/
theorem IsSaddle.exists_level_le (h : IsSaddle B u₀) (hB : 8 < B) {x₀ : ℝ}
    (hx₀ : x₀ = 1 / 4 ∨ x₀ = -(1 / 4)) :
    ∃ L < (potential B u₀).re, ∀ᶠ x in 𝓝 x₀, ∀ y ∈ Icc u₀.im 0, level B x y ≤ L := by
  have hx : x₀ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := by rcases hx₀ with rfl | rfl <;> norm_num
  have hre := h.re_lt_quarter hB
  have h1 := h.level_lt (Ioo_subset_Icc_self hx) (by
    rcases hx₀ with rfl | rfl
    · exact hre.ne'
    · exact (by linarith [h.re_mem.1] : -(1 / 4) < u₀.re).ne)
  obtain ⟨L, hL, hLV⟩ := exists_between (max_lt h1 (h.level_zero_lt hB hx₀))
  refine ⟨L, hLV, ?_⟩
  filter_upwards [Ioo_mem_nhds hx.1 hx.2, (continuousAt_level hx u₀.im).eventually_lt_const
    ((le_max_left _ _).trans_lt hL), (continuousAt_level hx 0).eventually_lt_const
    ((le_max_right _ _).trans_lt hL)] with x hx' h3 h4 y hy
  exact ((convexOn_level B (Ioo_subset_Icc_self hx')).le_max_of_mem_Icc (mem_univ u₀.im)
    (mem_univ 0) hy).trans (max_le h3.le h4.le)

/-- The summand on the lower side, in terms of the potential. -/
theorem summand_mul_exp (B : ℝ) (N : ℕ) (r u : ℂ) :
    Complex.sin (2 * π * u) * cexp (I * π * B * N * u ^ 2 / 2) * r * cexp (-(2 * π * I * N * u)) =
      Complex.sin (2 * π * u) * (r * cexp (-N * innerRate u)) * cexp (N * potential B u) := by
  have h : cexp (N * potential B u) = cexp (N * innerRate u) * cexp (I * π * B * N * u ^ 2 / 2) *
      cexp (-(2 * π * I * N * u)) := by
    rw [potential, ← exp_add, ← exp_add]
    ring_nf
  have h2 : cexp (-N * innerRate u) * cexp (N * innerRate u) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  rw [h]
  linear_combination (-(Complex.sin (2 * π * u) * cexp (I * π * B * N * u ^ 2 / 2) * r *
    cexp (-(2 * π * I * N * u)))) * h2

/-- The common part of the potential is continuous over the strip. -/
theorem continuousAt_innerRate {u : ℂ} (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    ContinuousAt innerRate u := by
  have h : innerRate = fun u => potential 0 u + 2 * π * I * u := by
    funext u
    rw [potential]
    simp
  rw [h]
  exact (hasDerivAt_potential hu).continuousAt.add (by fun_prop)

/-- **The sum over the outer colour.** -/
theorem exists_tendsto_sum_deriv (hB : 8 < B) (h : IsSaddle B u₀) {R : ℕ → ℂ → ℂ} {A : ℂ → ℂ}
    {n : ℕ → ℕ} (hn : Tendsto (fun N => (n N : ℝ) / N) atTop (𝓝 (1 / 4)))
    (hR : ∀ᶠ N in atTop, DifferentiableOn ℂ (R N) {u | |u.re| < 13 / 50})
    (heven : ∀ᶠ N in atTop, ∀ u : ℂ, |u.re| < 13 / 50 → R N (-u) = R N u)
    (hlim : TendstoLocallyUniformlyOn (fun N u => R N u * cexp (-N * innerRate u)) A atTop
      {u | |u.re| < 13 / 50})
    (hA : A u₀ ≠ 0) :
    ∃ C : ℂ, C ≠ 0 ∧ Tendsto (fun N : ℕ => (-1) ^ N * (∑ k ∈ Finset.Ico (n N) (N - n N),
        deriv (fun u => Complex.sin (2 * π * u) * cexp (I * π * B * N * u ^ 2 / 2) * R N u)
          ((2 * k + 1) / (2 * N) - 1 / 2)) /
        (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * cexp (N * potential B u₀))) atTop (𝓝 C) := by
  have hπ := Real.pi_pos
  set V := potential B u₀ with hV
  have hY : 0 < -u₀.im := neg_pos.2 h.im_neg
  have hx := h.re_mem.1
  have hx' := h.re_lt_quarter hB
  set U : Set ℂ := {u | |u.re| < 13 / 50} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_re.abs continuous_const
  have hmemU : ∀ {u : ℂ}, u ∈ U ↔ |u.re| < 13 / 50 := by simp [hUdef]
  have hUs : ∀ u ∈ U, u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) := fun u hu => by
    have := abs_lt.1 (hmemU.1 hu)
    constructor <;> linarith
  set K : Set ℂ := Icc (-(51 / 200)) (51 / 200) ×ℂ Icc u₀.im 0 with hKdef
  have hK : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hKU : K ⊆ U := fun u hu => by
    rw [hKdef, mem_reProdIm] at hu
    exact hmemU.2 (abs_lt.2 ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩)
  -- the factor of the exponential
  set f : ℕ → ℂ → ℂ := fun N u =>
    Complex.sin (2 * π * u) * (R N u * cexp (-N * innerRate u)) with hf
  have hRc : ∀ᶠ N : ℕ in atTop, ContinuousOn (fun u => R N u * cexp (-N * innerRate u)) U :=
    hR.mono fun N hN => hN.continuousOn.mul (ContinuousOn.cexp (continuousOn_const.mul fun u hu =>
      (continuousAt_innerRate (hUs u hu)).continuousWithinAt))
  have hfc : ∀ᶠ N in atTop, ContinuousOn (f N) U := hRc.mono fun N hN => by fun_prop
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ᶠ N in atTop, ∀ u ∈ K, ‖f N u‖ ≤ M := by
    obtain ⟨M₁, hM₁⟩ := exists_norm_le_of_tendsto hRc hlim hK hKU
    obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
      (by fun_prop : ContinuousOn (fun u => Complex.sin (2 * π * u)) K)
    refine ⟨M₂ * M₁, hM₁.mono fun N hN u hu => ?_⟩
    rw [hf, norm_mul]
    exact mul_le_mul (hM₂ u hu) (hN u hu) (norm_nonneg _) ((norm_nonneg _).trans (hM₂ u hu))
  -- the level at the sides
  obtain ⟨L, hL, hLx⟩ : ∃ L < V.re, ∀ᶠ N : ℕ in atTop, ∀ x : ℝ, (x = n N / N ∨ x = 1 - n N / N) →
      ∀ y ∈ Icc u₀.im 0, level B (x - 1 / 2) y ≤ L := by
    obtain ⟨L₁, hL₁, h₁⟩ := h.exists_level_le hB (x₀ := 1 / 4) (.inl rfl)
    obtain ⟨L₂, hL₂, h₂⟩ := h.exists_level_le hB (x₀ := -(1 / 4)) (.inr rfl)
    refine ⟨max L₁ L₂, max_lt hL₁ hL₂, ?_⟩
    have t1 : Tendsto (fun N : ℕ => (n N : ℝ) / N - 1 / 2) atTop (𝓝 (-(1 / 4))) := by
      have := hn.sub_const (1 / 2)
      norm_num at this ⊢
      exact this
    have t2 : Tendsto (fun N : ℕ => 1 - (n N : ℝ) / N - 1 / 2) atTop (𝓝 (1 / 4)) := by
      have := (hn.const_sub 1).sub_const (1 / 2)
      norm_num at this ⊢
      exact this
    filter_upwards [t1.eventually h₂, t2.eventually h₁] with N hN1 hN2 x hx y hy
    rcases hx with rfl | rfl
    · exact (hN1 y hy).trans (le_max_right _ _)
    · exact (hN2 y hy).trans (le_max_left _ _)
  -- the colours that are kept
  have hbox : ∀ᶠ N : ℕ in atTop, 0 < N ∧ 2 * n N ≤ N ∧ (n N : ℝ) / N ∈ Icc (49 / 200) (1 / 2) := by
    filter_upwards [eventually_gt_atTop 0, hn.eventually (Ioo_mem_nhds (a := 49 / 200)
      (b := 1 / 2) (by norm_num) (by norm_num))] with N hN hN1
    have hN' : (0 : ℝ) < N := Nat.cast_pos.2 hN
    refine ⟨hN, ?_, hN1.1.le, hN1.2.le⟩
    have := (div_lt_iff₀ hN').1 hN1.2
    have : ((2 * n N : ℕ) : ℝ) ≤ N := by push_cast; linarith
    exact_mod_cast this
  -- the summand
  set T : ℕ → ℂ → ℂ := fun N u =>
    Complex.sin (2 * π * u) * cexp (I * π * B * N * u ^ 2 / 2) * R N u with hT
  have hTf : ∀ (N : ℕ) (u : ℂ), T N u * cexp (-(2 * π * I * N * u)) =
      f N u * cexp (N * potential B u) := fun N u => summand_mul_exp B N (R N u) u
  -- the error
  have herr : ∀ᶠ N : ℕ in atTop, ‖(∑ k ∈ Finset.Ico (n N) (N - n N),
      deriv (T N) ((2 * k + 1) / (2 * N) - 1 / 2)) + 4 * π * I * N ^ 2 *
        ∫ x : ℝ in (n N / N : ℝ)..1 - n N / N, T N (x - (-u₀.im : ℝ) * I - 1 / 2) *
          doubleKernel N (x - (-u₀.im : ℝ) * I)‖ ≤
      2 * π * N ^ 2 * (4 * -u₀.im * (M * Real.exp (N * L))) := by
    filter_upwards [hbox, hM, hLx, hR, heven] with N hN hMN hLN hRN hevN
    have hTd : DifferentiableOn ℂ (T N) U := DifferentiableOn.mul (by fun_prop) hRN
    have key := norm_sum_deriv_add_le (f := fun z => T N (z - 1 / 2)) (U := (· - 1 / 2) ⁻¹' U)
      (Y := -u₀.im) (S := M * Real.exp (N * L)) (hU.preimage (by fun_prop))
      (hTd.comp (by fun_prop) fun z hz => hz) hN.1 hN.2.1 hY (fun z hz => ?_)
      (fun z h1 h2 _ => hmemU.2 ?_) fun x hx y hy => ?_
    · simpa only [deriv_comp_sub_const] using key
    · have h1 := hevN (z - 1 / 2) (hmemU.1 hz)
      rw [show 1 - z - 1 / 2 = -(z - 1 / 2) by ring]
      simp only [hT]
      rw [h1, mul_neg, Complex.sin_neg, neg_sq]
      ring
    · have h3 : (z - 1 / 2).re = z.re - 1 / 2 := by simp
      rw [h3, abs_lt]
      constructor <;> linarith [hN.2.2.1]
    · rw [neg_neg] at hy
      set u : ℂ := x + y * I - 1 / 2 with hu
      have hre : u.re = x - 1 / 2 := by simp [hu]
      have him : u.im = y := by simp [hu]
      have huK : u ∈ K := by
        rw [hKdef, mem_reProdIm, hre, him]
        obtain ⟨h1, h2⟩ := hN.2.2
        refine ⟨?_, hy⟩
        rcases hx with rfl | rfl <;> constructor <;> linarith
      have h1 : Real.exp (2 * π * N * y) = ‖cexp (-(2 * π * I * N * u))‖ := by
        rw [norm_exp]
        congr 1
        simp [him]
      rw [h1, ← norm_mul, hTf, norm_mul, norm_exp]
      refine mul_le_mul (hMN u huK) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        ((norm_nonneg _).trans (hMN u huK))
      rw [← ofReal_natCast, re_ofReal_mul, re_potential (hUs u (hKU huK)), hre, him]
      exact mul_le_mul_of_nonneg_left (hLN x hx y hy) (Nat.cast_nonneg N)
  -- the line through the saddle
  set φ : ℝ → ℂ := fun t => potential B (u₀ + t) - V with hφ
  set g : ℕ → ℝ → ℂ := fun N t => f N (u₀ + t) / (1 + rootExp N (-(u₀ + t + 1 / 2))) ^ 2 with hg
  set J : ℕ → ℂ := fun N => ∫ t : ℝ in (n N / N - (1 / 2 + u₀.re) : ℝ)..1 - n N / N -
    (1 / 2 + u₀.re), g N t * cexp (N * φ t) with hJ
  have hline : ∀ᶠ N : ℕ in atTop, ∫ x : ℝ in (n N / N : ℝ)..1 - n N / N,
      T N (x - (-u₀.im : ℝ) * I - 1 / 2) * doubleKernel N (x - (-u₀.im : ℝ) * I) =
        (-1) ^ N * cexp (N * V) * J N := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have h1 := intervalIntegral.integral_comp_sub_right (a := (n N / N : ℝ)) (b := 1 - n N / N)
      (fun t : ℝ => g N t * cexp (N * φ t)) (1 / 2 + u₀.re)
    simp only [hJ]
    rw [← h1, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have h2 : (x : ℂ) - (-u₀.im : ℝ) * I - 1 / 2 = u₀ + ((x - (1 / 2 + u₀.re) : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
      ring
    have h3 : (x : ℂ) - (-u₀.im : ℝ) * I = u₀ + ((x - (1 / 2 + u₀.re) : ℝ) : ℂ) + 1 / 2 := by
      rw [← h2]; ring
    simp only [hg, hφ]
    rw [h2, h3, doubleKernel_add_half hN]
    generalize u₀ + ((x - (1 / 2 + u₀.re) : ℝ) : ℂ) = u
    have h4 : cexp (N * potential B u) = cexp (N * V) * cexp (N * (potential B u - V)) := by
      rw [← exp_add]; ring_nf
    have h5 := hTf N u
    rw [h4] at h5
    rw [← mul_div_assoc, div_mul_eq_mul_div, ← mul_div_assoc]
    congr 1
    linear_combination (-1) ^ N * h5
  have hG : Complex.sin (2 * π * u₀) * A u₀ ≠ 0 := by
    refine mul_ne_zero (fun h0 => ?_) hA
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
    have h1 := congrArg Complex.re hk
    simp only [mul_re, re_ofNat, im_ofNat, ofReal_re, ofReal_im, intCast_re, intCast_im, mul_im,
      mul_zero, zero_mul, sub_zero, add_zero] at h1
    have h2 : (k : ℝ) = 2 * u₀.re := mul_right_cancel₀ hπ.ne' (by linarith)
    have h3 : (0 : ℝ) < k := by linarith
    have h4 : (k : ℝ) < 1 := by linarith
    have h3 : 0 < k := by exact_mod_cast h3
    have h4 : k < 1 := by exact_mod_cast h4
    omega
  have hσ : 0 < (π / Complex.cos (π * u₀) - I * π * B).re := by
    have hc : 0 < (Complex.cos (π * u₀)).re := by
      have h1 : (π * u₀).re = π * u₀.re := re_ofReal_mul _ _
      have h2 := mul_pos (Real.cos_pos_of_mem_Ioo (x := π * u₀.re) ⟨by nlinarith, by nlinarith⟩)
        (Real.cosh_pos (π * u₀).im)
      have h3 : (Complex.cos (π * u₀)).re = Real.cos (π * u₀).re * Real.cosh (π * u₀).im := by
        rw [Complex.cos_eq, ← ofReal_cos, ← ofReal_sin, ← ofReal_cosh, ← ofReal_sinh]
        simp only [sub_re, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im]
        ring
      rwa [h3, h1]
    have h0 : 0 < normSq (Complex.cos (π * u₀)) := normSq_pos.2 fun h => by simp [h] at hc
    have h1 : (π / Complex.cos (π * u₀) - I * π * B).re =
        π * ((Complex.cos (π * u₀)).re / normSq (Complex.cos (π * u₀))) := by
      rw [sub_re, div_eq_mul_inv, re_ofReal_mul, inv_re]
      simp
    rw [h1]
    positivity
  have hmain : Tendsto (fun N : ℕ => (√N : ℂ) * J N) atTop
      (𝓝 (Complex.sin (2 * π * u₀) * A u₀ *
        (2 * π / (π / Complex.cos (π * u₀) - I * π * B)) ^ (1 / 2 : ℂ))) := by
    have hE : ∀ (N : ℕ) (t : ℝ), ‖rootExp N (-(u₀ + t + 1 / 2))‖ =
        Real.exp (-(2 * π * -u₀.im) * N) := fun N t => by
      rw [norm_rootExp]
      congr 1
      simp
      ring
    have hq : Tendsto (fun N : ℕ => Real.exp (-(2 * π * -u₀.im) * N)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg
        (neg_neg_of_pos (by positivity)))
    have hmem : ∀ t ∈ Icc (-(51 / 200) - u₀.re) (51 / 200 - u₀.re), u₀ + (t : ℂ) ∈ K :=
      fun t ht => by
        rw [hKdef, mem_reProdIm]
        simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
        exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, le_rfl, h.im_neg.le⟩
    refine tendsto_sqrt_mul_integral (φ := φ) (g := g) (M := M / (1 / 2) ^ 2)
      (A := -(51 / 200) - u₀.re) (B := 51 / 200 - u₀.re) hσ ?_ ?_ ?_ ?_ ?_ ?_ hG
      (hn.sub_const (1 / 2 + u₀.re)) ((hn.const_sub 1).sub_const (1 / 2 + u₀.re)) ?_ ?_
    · intro t ht
      refine (ContinuousAt.sub (ContinuousAt.comp (g := potential B) (f := fun t : ℝ => u₀ + t)
        (hasDerivAt_potential (hUs _ (hKU (hmem t ht)))).continuousAt (by fun_prop))
        continuousAt_const).continuousWithinAt
    · have hnear : ∀ᶠ u in 𝓝 u₀, HasDerivAt (potential B) (potentialDeriv B u) u := by
        filter_upwards [continuous_re.continuousAt.eventually
          (Ioo_mem_nhds h.re_mem_strip.1 h.re_mem_strip.2)] with u hu using hasDerivAt_potential hu
      have h1 := (isLittleO_of_critical hnear h.deriv_eq
        (hasDerivAt_potentialDeriv h.re_mem_strip)).comp_tendsto
        (continuous_ofReal.tendsto' 0 0 ofReal_zero)
      refine (h1.congr_left fun t => ?_).trans_le fun t => by simp
      simp only [Function.comp_apply, hφ]
      ring
    · intro t ht ht0
      have h1 := hmem t ht
      rw [hφ, sub_re, sub_neg, re_potential (hUs _ (hKU h1))]
      simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero]
      exact h.level_lt ⟨by linarith [ht.1], by linarith [ht.2]⟩ (by simpa using ht0)
    · filter_upwards [hfc, hq.eventually_lt_const one_pos] with N hN hqN
      have hr : Continuous fun t : ℝ => rootExp N (-(u₀ + t + 1 / 2)) :=
        (differentiable_rootExp N).continuous.comp (by fun_prop)
      refine ContinuousOn.div (hN.comp (by fun_prop) fun t ht => hKU (hmem t ht))
        ((continuous_const.add hr).pow 2).continuousOn fun t _ => pow_ne_zero 2 fun h0 => ?_
      have h1 := hE N t
      rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h1
      linarith
    · filter_upwards [hM, hq.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)] with N hN hqN t ht
      have h1 := norm_sub_norm_le (1 : ℂ) (-rootExp N (-(u₀ + t + 1 / 2)))
      rw [norm_neg, hE, norm_one, sub_neg_eq_add] at h1
      have h2 := hN _ (hmem t ht)
      rw [hg, norm_div, norm_pow]
      exact div_le_div₀ ((norm_nonneg _).trans h2) h2 (by norm_num)
        (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
    · intro t ht
      have h1 : Tendsto (fun N => u₀ + (t N : ℂ)) atTop (𝓝 u₀) := by
        simpa using ((continuous_ofReal.tendsto 0).comp ht).const_add u₀
      have h2 : Tendsto (fun N => R N (u₀ + t N) * cexp (-N * innerRate (u₀ + t N))) atTop
          (𝓝 (A u₀)) := by
        have h0 : u₀ ∈ U := hmemU.2 (abs_lt.2 ⟨by linarith, by linarith⟩)
        exact hlim.tendsto_comp (hlim.continuousOn hRc.frequently u₀ h0) h0
          (tendsto_nhdsWithin_iff.2 ⟨h1, h1.eventually (hU.mem_nhds h0)⟩)
      have h3 : Tendsto (fun N => rootExp N (-(u₀ + t N + 1 / 2))) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.2 (hq.congr fun N => (hE N (t N)).symm)
      have h4 : Tendsto (fun N => Complex.sin (2 * π * (u₀ + t N))) atTop
          (𝓝 (Complex.sin (2 * π * u₀))) :=
        ((Complex.continuous_sin.comp (continuous_const_mul (2 * (π : ℂ)))).tendsto _).comp h1
      have h5 := (h4.mul h2).div ((h3.const_add 1).pow 2) (by simp)
      rw [add_zero, one_pow, div_one] at h5
      exact h5
    · constructor <;> linarith
    · constructor <;> linarith
  refine ⟨-4 * π * I * (Complex.sin (2 * π * u₀) * A u₀ *
    (2 * π / (π / Complex.cos (π * u₀) - I * π * B)) ^ (1 / 2 : ℂ)), ?_, ?_⟩
  · have hσ0 : π / Complex.cos (π * u₀) - I * π * B ≠ 0 := fun h => by simp [h] at hσ
    refine mul_ne_zero (by simp [hπ.ne']) (mul_ne_zero hG ?_)
    rw [cpow_ne_zero_iff_of_exponent_ne_zero (by norm_num)]
    exact div_ne_zero (by simp [hπ.ne']) hσ0
  · have hsmall : Tendsto (fun N : ℕ => 8 * π * -u₀.im * M * (√N * Real.exp (-(V.re - L) * N)))
        atTop (𝓝 0) := by
      have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (V.re - L)
        (sub_pos.2 hL)).comp tendsto_natCast_atTop_atTop
      simpa [Real.sqrt_eq_rpow] using h1.const_mul (8 * π * -u₀.im * M)
    have hpow : ∀ N : ℕ, 0 < N → (N : ℝ) ^ (3 / 2 : ℝ) * √N = (N : ℝ) ^ 2 := fun N hN => by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (Nat.cast_pos.2 hN), ← Real.rpow_natCast]
      norm_num
    have hlast := (hmain.const_mul (-4 * π * I)).add (squeeze_zero_norm' ?_ hsmall :
      Tendsto (fun N : ℕ => (-1) ^ N * ((∑ k ∈ Finset.Ico (n N) (N - n N),
        deriv (T N) ((2 * k + 1) / (2 * N) - 1 / 2)) + 4 * π * I * N ^ 2 *
          ∫ x : ℝ in (n N / N : ℝ)..1 - n N / N, T N (x - (-u₀.im : ℝ) * I - 1 / 2) *
            doubleKernel N (x - (-u₀.im : ℝ) * I)) / (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) * cexp (N * V)))
        atTop (𝓝 0))
    · rw [add_zero] at hlast
      refine hlast.congr' ?_
      filter_upwards [hline, eventually_gt_atTop 0] with N hN hN0
      have h1 : (-1 : ℂ) ^ N * (-1) ^ N = 1 := by rw [← mul_pow]; simp
      have h2 : (N : ℂ) ^ 2 = (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * √N := by
        exact_mod_cast (hpow N hN0).symm
      have h3 : (((N : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (Real.rpow_pos_of_pos (Nat.cast_pos.2 hN0) _).ne'
      have h4 := exp_ne_zero (N * V)
      rw [hN, h2, mul_add, add_div, add_comm, add_assoc, add_eq_left]
      field_simp
      linear_combination (4 * π * I * √N * J N) * h1
    · filter_upwards [herr, eventually_gt_atTop 0] with N hN hN0
      have h3 := Real.rpow_pos_of_pos (Nat.cast_pos.2 hN0 : (0 : ℝ) < N) (3 / 2)
      rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_real,
        Real.norm_of_nonneg h3.le, norm_exp, ← ofReal_natCast, re_ofReal_mul,
        div_le_iff₀ (mul_pos h3 (Real.exp_pos _))]
      refine hN.trans_eq ?_
      have h4 : Real.exp (N * L) = Real.exp (-(V.re - L) * N) * Real.exp (N * V.re) := by
        rw [← Real.exp_add]; ring_nf
      rw [h4, ← hpow N hN0]
      ring

end KashaevVolumeConjecture.TwistKnots

end
