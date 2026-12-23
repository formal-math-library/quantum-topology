import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The jump of the winding across a loop

When a point of the plane crosses a loop transversally from the right to the left, the angle that
the loop sweeps out as seen from the point grows by `2π`.
-/

noncomputable section

open Complex Filter Set MeasureTheory
open scoped Topology ComplexConjugate

namespace Canon

/-- The angle that the loop `g` of period one sweeps out as seen from `p`. -/
def sweptAngle (g : ℝ → ℂ) (p : ℂ) : ℝ := ∫ s in (0 : ℝ)..1, (deriv g s / (g s - p)).im

variable {g d : ℝ → ℂ} {p : ℂ} {a b : ℝ}

/-- Along an arc whose multiple by `κ` misses the negative real axis the swept angle is the
difference of the arguments at the ends. -/
lemma integral_im_deriv_div_eq_arg (hg : ContDiff ℝ 1 g) {κ : ℂ} (hκ : κ ≠ 0) (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, κ * (g s - p) ∈ slitPlane) :
    ∫ s in a..b, (deriv g s / (g s - p)).im =
      arg (κ * (g b - p)) - arg (κ * (g a - p)) := by
  have hne : ∀ s ∈ Icc a b, g s - p ≠ 0 := fun s hs e =>
    slitPlane_ne_zero (h s hs) (by rw [e, mul_zero])
  have hc : ContinuousOn (fun s => deriv g s / (g s - p)) (Icc a b) :=
    ((hg.continuous_deriv le_rfl).continuousOn).div
      ((hg.continuous.sub continuous_const).continuousOn) hne
  have hd : ∀ s ∈ uIcc a b,
      HasDerivAt (fun u => log (κ * (g u - p))) (deriv g s / (g s - p)) s := fun s hs => by
    rw [uIcc_of_le hab] at hs
    refine ((((hg.differentiable one_ne_zero s).hasDerivAt).sub_const p).const_mul κ
      |>.clog_real (h s hs)).congr_deriv ?_
    rw [mul_div_mul_left _ _ hκ]
  have hI : IntervalIntegrable (fun s => deriv g s / (g s - p)) volume a b :=
    hc.intervalIntegrable_of_Icc hab
  have := imCLM.intervalIntegral_comp_comm hI
  simp only [imCLM_apply] at this
  rw [this, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hI, sub_im, log_im, log_im]

/-- The swept angle over an arc depends continuously on a point off the arc. -/
lemma continuousAt_integral_im_deriv_div (hg : ContDiff ℝ 1 g) (hab : a ≤ b)
    (h : ∀ s ∈ Icc a b, g s ≠ p) :
    ContinuousAt (fun q => ∫ s in a..b, (deriv g s / (g s - q)).im) p := by
  have hev : ∀ᶠ q in 𝓝 p, ∀ s ∈ Icc a b, g s ≠ q := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous fun z : ℂ × ℝ => g z.2 - z.1 :=
      (hg.continuous.comp continuous_snd).sub continuous_fst
    filter_upwards [hc.continuousAt.eventually_ne (sub_ne_zero.2 (h s hs))] with z hz
    exact sub_ne_zero.1 hz
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ContinuousOn.continuousAt ?_ (Metric.ball_mem_nhds p hρ)
  rw [continuousOn_iff_continuous_domRestrict]
  let F : Metric.ball p ρ → ℝ → ℝ := fun q s =>
    (deriv g s / (g (Set.projIcc a b hab s) - q)).im
  have hF : Continuous (Function.uncurry F) := by
    refine continuous_im.comp (Continuous.div ((hg.continuous_deriv le_rfl).comp continuous_snd)
      ?_ fun z => sub_ne_zero.2 (hball z.1 z.1.2 _ (Set.projIcc a b hab z.2).2))
    exact (hg.continuous.comp (continuous_subtype_val.comp
      (continuous_projIcc.comp continuous_snd))).sub (continuous_subtype_val.comp continuous_fst)
  refine (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF a b).congr
    fun q => intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le hab] at hs
  simp [F, Set.projIcc_of_mem hab hs]

/-- A point that crosses a loop transversally from the right to the left leaves it at once, and
the swept angle grows by `2π`. -/
theorem sweptAngle_jump (hg : ContDiff ℝ 1 g) (hper : Function.Periodic g 1) {s₀ u : ℝ} {e : ℂ}
    (hd : HasDerivAt d e u) (hx : g s₀ = d u) (honly : ∀ s, g s = d u → ∃ k : ℤ, s = s₀ + k)
    (hpos : 0 < (conj (deriv g s₀) * e).im) :
    (∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ s, g s ≠ d (u + h) ∧ g s ≠ d (u - h)) ∧
      Tendsto (fun h => sweptAngle g (d (u + h)) - sweptAngle g (d (u - h))) (𝓝[>] 0)
        (𝓝 (2 * Real.pi)) := by
  set v := deriv g s₀
  set κ := conj v with hκdef
  have hv : v ≠ 0 := by rintro h; simp [κ, h] at hpos
  have hκ : κ ≠ 0 := by simpa [κ] using hv
  set N := ‖v‖ with hN
  have hN0 : 0 < N := norm_pos_iff.2 hv
  set A := (κ * e).re
  set B := (κ * e).im
  set C := 2 * |A| / N ^ 2 + 1 with hC
  have hC0 : 0 < C := by positivity
  set η := min (N / 2) (B / (2 * N * (C + 1))) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by positivity)
  obtain ⟨δ₁, hδ₁, hg1⟩ := Metric.eventually_nhds_iff.1 ((hasDerivAt_iff_isLittleO_nhds_zero.1
    (hg.differentiable one_ne_zero s₀).hasDerivAt).def hη0)
  obtain ⟨δ₂, hδ₂, hd1⟩ := Metric.eventually_nhds_iff.1
    ((hasDerivAt_iff_isLittleO_nhds_zero.1 hd).def hη0)
  set ε := min (δ₁ / 2) (1 / 4) with hε
  have hε0 : 0 < ε := lt_min (half_pos hδ₁) (by norm_num)
  have hε4 : ε ≤ 1 / 4 := min_le_right _ _
  let z : ℝ → ℝ → ℂ := fun σ h => κ * (g (s₀ + σ) - d (u + h))
  have est : ∀ σ h, |σ| ≤ ε → |h| < δ₂ →
      |(z σ h).re - (N ^ 2 * σ - h * A)| ≤ N * η * (|σ| + |h|) ∧
        |(z σ h).im + h * B| ≤ N * η * (|σ| + |h|) := by
    intro σ h hσ hh
    have h1 := hg1 (y := σ) (by
      rw [dist_zero_right, Real.norm_eq_abs]; linarith [min_le_left (δ₁ / 2) (1 / 4 : ℝ)])
    have h2 := hd1 (y := h) (by rwa [dist_zero_right, Real.norm_eq_abs])
    have hsplit : z σ h - (((N ^ 2 * σ : ℝ) : ℂ) - h * (κ * e)) =
        κ * ((g (s₀ + σ) - g s₀ - σ • v) - (d (u + h) - d u - h • e)) := by
      simp only [z, real_smul, hx]
      push_cast
      rw [hN, ← Complex.mul_conj' v, hκdef]
      ring
    have hb : ‖z σ h - (((N ^ 2 * σ : ℝ) : ℂ) - h * (κ * e))‖ ≤ N * η * (|σ| + |h|) := by
      rw [hsplit, norm_mul, mul_assoc, show ‖κ‖ = N from norm_conj v]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) hN0.le
      simp only [Real.norm_eq_abs] at h1 h2
      linarith
    have hre := (abs_re_le_norm _).trans hb
    have him := (abs_im_le_norm _).trans hb
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul, zero_sub,
      sub_neg_eq_add] at hre him
    exact ⟨hre, him⟩
  have hNη : N * η ≤ N ^ 2 / 2 := by
    have : η ≤ N / 2 := min_le_left _ _
    nlinarith
  -- where the real part vanishes the point lies on the expected side
  have side : ∀ σ h, |σ| ≤ ε → |h| < δ₂ → h ≠ 0 → (z σ h).re = 0 → h * (z σ h).im < 0 := by
    intro σ h hσ hh hne hre
    obtain ⟨h1, h2⟩ := est σ h hσ hh
    rw [hre, zero_sub, abs_neg] at h1
    have hh0 : 0 < |h| := abs_pos.2 hne
    have hσh : |σ| ≤ C * |h| := by
      have h3 := abs_sub_abs_le_abs_sub (N ^ 2 * σ) (h * A)
      rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < N ^ 2)] at h3
      have h4 : N ^ 2 * (C * |h|) = 2 * (|h| * |A|) + N ^ 2 * |h| := by
        rw [hC]; field_simp
      have h5 : N * η * (|σ| + |h|) ≤ N ^ 2 / 2 * (|σ| + |h|) :=
        mul_le_mul_of_nonneg_right hNη (by positivity)
      refine le_of_mul_le_mul_left (a := N ^ 2) ?_ (by positivity)
      nlinarith
    have h6 : N * η * (C + 1) ≤ B / 2 := by
      have : η ≤ B / (2 * N * (C + 1)) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      nlinarith
    have h7 : |(z σ h).im + h * B| < B * |h| := by
      refine lt_of_le_of_lt (h2.trans (mul_le_mul_of_nonneg_left
        (add_le_add hσh le_rfl) (by positivity))) ?_
      nlinarith [mul_le_mul_of_nonneg_right h6 hh0.le, mul_pos hpos hh0]
    rcases hne.lt_or_gt with h0 | h0
    · rw [abs_of_neg h0] at h7
      nlinarith [(abs_lt.1 h7).1]
    · rw [abs_of_pos h0] at h7
      nlinarith [(abs_lt.1 h7).2]
  have hends : 0 < (z ε 0).re ∧ (z (-ε) 0).re < 0 := by
    have h1 := (est ε 0 (abs_of_pos hε0).le (by simpa using hδ₂)).1
    have h2 := (est (-ε) 0 (by rw [abs_neg, abs_of_pos hε0]) (by simpa using hδ₂)).1
    simp only [abs_zero, add_zero, zero_mul, sub_zero, abs_neg, abs_of_pos hε0] at h1 h2
    have h3 := mul_le_mul_of_nonneg_right hNη hε0.le
    have h4 : 0 < N ^ 2 * ε := by positivity
    constructor <;> nlinarith [(abs_le.1 h1).1, (abs_le.1 h2).2]
  have hfar : ∀ s ∈ Icc (s₀ + ε) (s₀ - ε + 1), g s ≠ d u := fun s hs he => by
    obtain ⟨k, rfl⟩ := honly s he
    have h1 : ((0 : ℤ) : ℝ) < k := by push_cast; linarith [hs.1]
    have h2 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hs.2]
    have := Int.cast_lt.1 h1
    have := Int.cast_lt.1 h2
    omega
  have hab : s₀ - ε ≤ s₀ + ε := by linarith
  have hbc : s₀ + ε ≤ s₀ - ε + 1 := by linarith
  -- the angle after the crossing, up to the part that varies continuously
  let R : ℂ → ℝ := fun q => ∫ s in (s₀ + ε)..(s₀ - ε + 1), (deriv g s / (g s - q)).im
  have hRc : ContinuousAt R (d u) := continuousAt_integral_im_deriv_div hg hbc hfar
  have hev : ∀ᶠ h in 𝓝 (0 : ℝ), |h| < δ₂ ∧ ∀ s ∈ Icc (s₀ + ε) (s₀ - ε + 1), g s ≠ d (u + h) := by
    refine (Metric.eventually_nhds_iff.2 ⟨δ₂, hδ₂, fun h hh => by
      simpa [Real.norm_eq_abs] using hh⟩).and ?_
    have hc : Tendsto (fun h : ℝ => d (u + h)) (𝓝 0) (𝓝 (d u)) := by
      have : Tendsto (fun h : ℝ => u + h) (𝓝 0) (𝓝 u) := by
        simpa using (continuous_const_add u).tendsto (0 : ℝ)
      exact hd.continuousAt.tendsto.comp this
    refine hc.eventually (p := fun q => ∀ s ∈ Icc (s₀ + ε) (s₀ - ε + 1), g s ≠ q)
      (isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_)
    have hcz : Continuous fun w : ℂ × ℝ => g w.2 - w.1 :=
      (hg.continuous.comp continuous_snd).sub continuous_fst
    filter_upwards [hcz.continuousAt.eventually_ne (sub_ne_zero.2 (hfar s hs))] with w hw
    exact sub_ne_zero.1 hw
  have hW : ∀ (c : ℂ) (h : ℝ), c ≠ 0 →
      (∀ σ, |σ| ≤ ε → c * z σ h ∈ slitPlane) →
      (∀ s ∈ Icc (s₀ + ε) (s₀ - ε + 1), g s ≠ d (u + h)) →
      (∀ s, g s ≠ d (u + h)) ∧ sweptAngle g (d (u + h)) =
        arg (c * z ε h) - arg (c * z (-ε) h) + R (d (u + h)) := by
    intro c h hc hslit hrest
    have hmain : ∀ s ∈ Icc (s₀ - ε) (s₀ + ε), c * κ * (g s - d (u + h)) ∈ slitPlane := fun s hs => by
      have := hslit (s - s₀) (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
      simpa [z, mul_assoc] using this
    have hall : ∀ s, g s ≠ d (u + h) := fun s he => by
      obtain ⟨s', hs', hgs⟩ := hper.exists_mem_Ico one_pos s (s₀ - ε)
      rw [hgs] at he
      rcases le_total s' (s₀ + ε) with hle | hle
      · refine slitPlane_ne_zero (hmain s' ⟨hs'.1, hle⟩) ?_
        rw [he, sub_self, mul_zero]
      · exact hrest s' ⟨hle, hs'.2.le⟩ he
    refine ⟨hall, ?_⟩
    have hcont : Continuous fun s => (deriv g s / (g s - d (u + h))).im :=
      continuous_im.comp ((hg.continuous_deriv le_rfl).div (hg.continuous.sub continuous_const)
        fun s => sub_ne_zero.2 (hall s))
    have hper' : Function.Periodic (fun s => (deriv g s / (g s - d (u + h))).im) 1 := fun s => by
      have hdg : deriv g (s + 1) = deriv g s := by
        rw [← deriv_comp_add_const (f := g) (a := 1) (x := s), funext hper]
      simp [hdg, hper s]
    have hshift := hper'.intervalIntegral_add_eq (s₀ - ε) 0
    rw [zero_add] at hshift
    rw [sweptAngle, ← hshift, ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (s₀ - ε) (s₀ + ε)) (hcont.intervalIntegrable (s₀ + ε) _),
      integral_im_deriv_div_eq_arg hg (mul_ne_zero hc hκ) hab hmain]
    simp [z, R, mul_assoc, sub_eq_add_neg]
  have slit : ∀ σ h, |σ| ≤ ε → |h| < δ₂ → h ≠ 0 →
      (0 < h → I * z σ h ∈ slitPlane) ∧ (h < 0 → -I * z σ h ∈ slitPlane) := fun σ h hσ hh hne => by
    simp only [mem_slitPlane_iff, neg_mul, neg_re, neg_im, I_mul_re, I_mul_im, neg_neg]
    by_cases hre : (z σ h).re = 0
    · have := side σ h hσ hh hne hre
      exact ⟨fun h0 => Or.inl (by nlinarith), fun h0 => Or.inl (by nlinarith)⟩
    · exact ⟨fun _ => Or.inr hre, fun _ => Or.inr (by simpa using hre)⟩
  have both : ∀ᶠ h in 𝓝[>] (0 : ℝ), (∀ s, g s ≠ d (u + h) ∧ g s ≠ d (u - h)) ∧
      sweptAngle g (d (u + h)) - sweptAngle g (d (u - h)) =
        arg (I * z ε h) - arg (I * z (-ε) h) + R (d (u + h)) -
          (arg (-I * z ε (-h)) - arg (-I * z (-ε) (-h)) + R (d (u - h))) := by
    have hneg : Tendsto (fun h : ℝ => -h) (𝓝 0) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds,
      (hneg.eventually hev).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with h h1 h2 (hpos' : 0 < h)
    have e1 := hW I h I_ne_zero (fun σ hσ => (slit σ h hσ h1.1 hpos'.ne').1 hpos') h1.2
    have e2 := hW (-I) (-h) (neg_ne_zero.2 I_ne_zero)
      (fun σ hσ => (slit σ (-h) hσ h2.1 (neg_ne_zero.2 hpos'.ne')).2 (neg_lt_zero.2 hpos')) h2.2
    rw [← sub_eq_add_neg] at e2
    exact ⟨fun s => ⟨e1.1 s, e2.1 s⟩, by rw [e1.2, e2.2]⟩
  refine ⟨both.mono fun h hh => hh.1, Tendsto.congr' (both.mono fun h hh => hh.2.symm) ?_⟩
  have hz : ∀ σ, ContinuousAt (fun h => z σ h) 0 := fun σ =>
    continuousAt_const.mul (continuousAt_const.sub
      (hd.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero u)))
  have hz' : ∀ σ, ContinuousAt (fun h => z σ (-h)) 0 := fun σ =>
    (hz σ).comp_of_eq continuousAt_id.neg neg_zero
  have hR1 : ContinuousAt (fun h : ℝ => R (d (u + h))) 0 :=
    hRc.comp_of_eq (hd.continuousAt.comp_of_eq (continuousAt_const.add continuousAt_id) (add_zero u))
      (by simp)
  have hR2 : ContinuousAt (fun h : ℝ => R (d (u - h))) 0 :=
    hRc.comp_of_eq (hd.continuousAt.comp_of_eq (continuousAt_const.sub continuousAt_id) (sub_zero u))
      (by simp)
  have him : ∀ c : ℂ, (c = I ∨ c = -I) → ∀ σ, (z σ 0).re ≠ 0 → c * z σ 0 ∈ slitPlane := by
    rintro c (rfl | rfl) σ hσ <;> refine mem_slitPlane_iff.2 (Or.inr ?_) <;> simpa using hσ
  have harg : ∀ c : ℂ, (c = I ∨ c = -I) → ∀ σ, (z σ 0).re ≠ 0 →
      ContinuousAt (fun h => arg (c * z σ h)) 0 ∧ ContinuousAt (fun h => arg (c * z σ (-h))) 0 :=
    fun c hc σ hσ => ⟨(continuousAt_arg (him c hc σ hσ)).comp_of_eq
        (continuousAt_const.mul (hz σ)) rfl,
      (continuousAt_arg (him c hc σ hσ)).comp_of_eq (continuousAt_const.mul (hz' σ)) (by simp)⟩
  have hE := ((((harg I (.inl rfl) ε hends.1.ne').1.sub (harg I (.inl rfl) (-ε) hends.2.ne).1).add
    hR1).sub ((((harg (-I) (.inr rfl) ε hends.1.ne').2.sub
      (harg (-I) (.inr rfl) (-ε) hends.2.ne).2)).add hR2)).tendsto
  refine tendsto_nhdsWithin_of_tendsto_nhds ?_
  convert hE using 2
  · rfl
  show 2 * Real.pi = arg (I * z ε 0) - arg (I * z (-ε) 0) + R (d (u + 0)) -
    (arg (-I * z ε (-0)) - arg (-I * z (-ε) (-0)) + R (d (u - 0)))
  rw [neg_zero, add_zero, sub_zero, neg_mul, neg_mul,
    arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using hends.1),
    arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hends.2)]
  ring

end Canon
