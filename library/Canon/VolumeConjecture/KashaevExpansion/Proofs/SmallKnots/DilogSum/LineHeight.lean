import Canon.VolumeConjecture.KashaevExpansion.Proofs.SmallKnots.DilogSum.UpperRate
import Mathlib.Analysis.Calculus.FDeriv.Extend

/-!
# The height along a sloped line

Along `b = β + k a` the height has as derivative the real part of
`-(1 + k i) log (2 sin π (a + b i))`, also across the imaginary axis away from the origin, and as
second derivative an elementary function.

## Main definitions

* `VolumeConjecture.Expansion.lineHeight`, `lineSlope`, `lineCurvature`.

## Main results

* `VolumeConjecture.Expansion.hasDerivAt_lineHeight`, `hasDerivAt_lineSlope`
-/

noncomputable section

open Complex Set Filter Topology
open WRT.FigureEightAsymptotics (lob lobDeriv hasDerivAt_lob lobDeriv_eq re_lob re_sin_add_mul_I
  im_sin_add_mul_I normSq_sin_add_mul_I sin_mem_slitPlane)
open scoped Real

namespace VolumeConjecture.Expansion

/-- The height along the line `b = β + k a`. -/
def lineHeight (k β a : ℝ) : ℝ := termHeight a (β + k * a)

/-- The sine at the point of the line. -/
def lineSine (k β a : ℝ) : ℂ := Complex.sin ((π * a : ℝ) + (π * (β + k * a) : ℝ) * I)

/-- The derivative of the height along the line. -/
def lineSlope (k β a : ℝ) : ℝ := (-((1 + k * I) * Complex.log (2 * lineSine k β a))).re

/-- The second derivative of the height along the line. -/
def lineCurvature (k β a : ℝ) : ℝ :=
  -π * ((1 - k ^ 2) * Real.sin (2 * π * a) + 2 * k * Real.sinh (2 * π * (β + k * a))) /
    (Real.cosh (2 * π * (β + k * a)) - Real.cos (2 * π * a))

variable {k β a : ℝ}

theorem lineSine_mem_slitPlane (ha : a ∈ Ioo (-(1 / 2) : ℝ) 1) (h : 0 < a ∨ β + k * a ≠ 0) :
    2 * lineSine k β a ∈ slitPlane := by
  have hs : lineSine k β a ∈ slitPlane := by
    rcases h with h | h
    · refine mem_slitPlane_iff.2 (.inl ?_)
      rw [lineSine, re_sin_add_mul_I]
      exact mul_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h)
        (mul_lt_of_lt_one_right Real.pi_pos ha.2)) (Real.cosh_pos _)
    · exact sin_mem_slitPlane ⟨by nlinarith [ha.1, Real.pi_pos], by nlinarith [ha.2, Real.pi_pos]⟩
        (mul_ne_zero Real.pi_ne_zero h)
  rw [mem_slitPlane_iff] at hs ⊢
  simpa using hs

theorem hasDerivAt_linePoint (k β a : ℝ) :
    HasDerivAt (fun a : ℝ => ((π * a : ℝ) : ℂ) + (π * (β + k * a) : ℝ) * I)
      (π * (1 + k * I)) a := by
  have h1 : HasDerivAt (fun a : ℝ => ((π * a : ℝ) : ℂ)) (π : ℂ) a := by
    simpa using ((hasDerivAt_id a).const_mul π).ofReal_comp
  have h2 : HasDerivAt (fun a : ℝ => ((π * (β + k * a) : ℝ) : ℂ) * I) (((π * k : ℝ) : ℂ) * I) a :=
    ((((hasDerivAt_id a).const_mul k).const_add β).const_mul π).ofReal_comp.mul_const I
      |>.congr_deriv (by simp)
  refine (h1.add h2).congr_deriv ?_
  push_cast
  ring

/-- The derivative over the strip. -/
theorem hasDerivAt_lineHeight_strip (h₀ : 0 < a) (h₁ : a < 1) :
    HasDerivAt (lineHeight k β) (lineSlope k β a) a := by
  set α : ℂ := ((π * a : ℝ) : ℂ) + (π * (β + k * a) : ℝ) * I with hα
  have hre : α.re = π * a := by simp [hα]
  have hm : 0 < α.re ∧ α.re < π := by
    rw [hre]; exact ⟨mul_pos Real.pi_pos h₀, mul_lt_of_lt_one_right Real.pi_pos h₁⟩
  have h := (reCLM.hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_lob hm.1 hm.2).comp a (hasDerivAt_linePoint k β a))).div_const (2 * π)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [reCLM_apply, lobDeriv_eq hm.1 hm.2, lineSlope, lineSine, ← hα]
    simp only [mul_re, mul_im, neg_re, neg_im, add_re, add_im, one_re, one_im, I_re, I_im,
      ofReal_re, ofReal_im, re_ofNat, im_ofNat]
    field_simp
    ring
  · filter_upwards [isOpen_Ioo.mem_nhds (⟨h₀, h₁⟩ : a ∈ Ioo (0 : ℝ) 1)] with c hc
    simp only [lineHeight, termHeight, Function.comp_apply, reCLM_apply]
    rw [re_lob (by simpa using mul_pos Real.pi_pos hc.1)
      (by simpa using mul_lt_of_lt_one_right Real.pi_pos hc.2)]
    simp

/-- The second derivative. -/
theorem hasDerivAt_lineSlope (ha : a ∈ Ioo (-(1 / 2) : ℝ) 1) (h : 0 < a ∨ β + k * a ≠ 0) :
    HasDerivAt (lineSlope k β) (lineCurvature k β a) a := by
  have hs := lineSine_mem_slitPlane ha h
  set α : ℂ := ((π * a : ℝ) : ℂ) + (π * (β + k * a) : ℝ) * I with hα
  have hsin : HasDerivAt (fun c : ℝ => 2 * lineSine k β c)
      (2 * (Complex.cos α * (π * (1 + k * I)))) a :=
    ((Complex.hasDerivAt_sin α).comp a (hasDerivAt_linePoint k β a)).const_mul 2
  have hd := reCLM.hasFDerivAt.comp_hasDerivAt a
    (((hsin.clog_real hs).const_mul (1 + k * I : ℂ)).neg)
  refine (hd.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun c => by
    simp [lineSlope])
  have hne : lineSine k β a ≠ 0 := fun e => slitPlane_ne_zero hs (by rw [e, mul_zero])
  have hD := Complex.normSq_pos.2 hne
  rw [lineSine, normSq_sin_add_mul_I] at hD
  have hcot : Complex.cot α = (((Real.sin (π * a) * Real.cos (π * a) : ℝ) : ℂ) -
      ((Real.sinh (π * (β + k * a)) * Real.cosh (π * (β + k * a)) : ℝ) : ℂ) * I) /
        ((Real.sin (π * a) ^ 2 + Real.sinh (π * (β + k * a)) ^ 2 : ℝ) : ℂ) := by
    rw [lineSine, ← hα] at hne
    rw [Complex.cot_eq_cos_div_sin, div_eq_div_iff hne (ofReal_ne_zero.2 hD.ne'), hα,
      Complex.cos_add_mul_I, Complex.sin_add_mul_I]
    push_cast
    linear_combination (Complex.cos (π * a) * Complex.sinh (π * (β + k * a)) ^ 2 *
      Complex.cosh (π * (β + k * a))) * Complex.I_sq -
      (Complex.sin (π * a) * Complex.sinh (π * (β + k * a)) * I) *
        (Complex.sin_sq_add_cos_sq ((π : ℂ) * a) -
          Complex.cosh_sq_sub_sinh_sq ((π : ℂ) * (β + k * a)))
  rw [show lineSine k β a = Complex.sin α from rfl, reCLM_apply,
    show (1 + k * I : ℂ) * (2 * (Complex.cos α * (π * (1 + k * I))) / (2 * Complex.sin α)) =
      π * (1 + k * I) ^ 2 * Complex.cot α by
        rw [Complex.cot_eq_cos_div_sin, mul_div_mul_left _ _ (two_ne_zero' ℂ)]
        ring, hcot, lineCurvature,
    show 2 * π * a = 2 * (π * a) by ring,
    show 2 * π * (β + k * a) = 2 * (π * (β + k * a)) by ring, Real.sin_two_mul, Real.sinh_two_mul,
    Real.cosh_two_mul, Real.cos_two_mul']
  rw [Complex.neg_re, mul_div_assoc', Complex.div_ofReal_re,
    show Real.cosh (π * (β + k * a)) ^ 2 + Real.sinh (π * (β + k * a)) ^ 2 -
      (Real.cos (π * a) ^ 2 - Real.sin (π * a) ^ 2) =
        2 * (Real.sin (π * a) ^ 2 + Real.sinh (π * (β + k * a)) ^ 2) by
      linarith [Real.cosh_sq (π * (β + k * a)), Real.sin_sq_add_cos_sq (π * a)]]
  simp only [pow_two, mul_re, mul_im, add_re, add_im, sub_re, sub_im, one_re, one_im, ofReal_re,
    ofReal_im, I_re, I_im]
  field_simp
  ring

/-- Reflected in the real axis the slope is the same. -/
theorem lineSlope_neg (ha : a ∈ Ioo (-(1 / 2) : ℝ) 1) (h : 0 < a ∨ β + k * a ≠ 0) :
    lineSlope (-k) (-β) a = lineSlope k β a := by
  have hs := lineSine_mem_slitPlane ha h
  have e : lineSine (-k) (-β) a = starRingEnd ℂ (lineSine k β a) := by
    rw [lineSine, lineSine, ← Complex.sin_conj]
    congr 1
    simp
    ring
  rw [lineSlope, lineSlope, e, show (2 : ℂ) * starRingEnd ℂ (lineSine k β a) =
    starRingEnd ℂ (2 * lineSine k β a) by simp [map_ofNat], Complex.log_conj _
      (slitPlane_arg_ne_pi hs)]
  simp [mul_re]

theorem lineHeight_neg (ha : a ∈ Ioo (-(1 / 2) : ℝ) 0) :
    lineHeight (-k) (-β) a = lineHeight k β a := by
  have h : -a ∈ Ico (0 : ℝ) (1 / 2) := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have e1 := termHeight_neg_left h (β + k * a)
  have e2 := termHeight_neg_left h (-(β + k * a))
  rw [neg_neg, abs_neg, termHeight_neg ⟨h.1, by linarith [h.2]⟩] at e2
  rw [neg_neg] at e1
  rw [lineHeight, lineHeight, show -β + -k * a = -(β + k * a) by ring, e1, e2]

/-- The derivative left of the axis above the real line. -/
theorem hasDerivAt_lineHeight_left (ha : a ∈ Ioo (-(1 / 2) : ℝ) 0) (hb : 0 < β + k * a) :
    HasDerivAt (lineHeight k β) (lineSlope k β a) a := by
  have hin : HasDerivAt (fun c => lineHeight (-k) β (-c)) (lineSlope (-k) β (-a) * -1) a :=
    (hasDerivAt_lineHeight_strip (by linarith [ha.2]) (by linarith [ha.1])).comp a
      (hasDerivAt_neg a)
  have hlin : HasDerivAt (fun c => π * (β + k * c)) (π * k) a := by
    simpa using (((hasDerivAt_id a).const_mul k).const_add β).const_mul π
  refine ((hlin.sub hin).congr_deriv ?_).congr_of_eventuallyEq ?_
  · have harg := arg_sin_neg_left (x := π * -a) (u := π * (β + k * a))
      ⟨by nlinarith [Real.pi_pos, ha.2], by nlinarith [Real.pi_pos, ha.1]⟩
      (mul_pos Real.pi_pos hb) (by nlinarith [Real.pi_pos, ha.1])
    have hl : ∀ z : ℂ, (Complex.log (2 * z)).im = arg z := fun z => by
      rw [log_im]; exact arg_real_mul z two_pos
    have hr : (Complex.log (2 * lineSine (-k) β (-a))).re =
        (Complex.log (2 * lineSine k β a)).re := by
      simp only [log_re, lineSine, norm_mul, Complex.norm_def, normSq_sin_add_mul_I]
      rw [mul_neg π a, Real.sin_neg, show -k * -a = k * a by ring, neg_sq]
    rw [show -(π * -a) = π * a by ring] at harg
    simp only [lineSlope, neg_re, mul_re, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
      I_re, I_im, mul_im, hr, hl]
    simp only [lineSine, show -k * -a = k * a by ring, harg]
    push_cast
    ring
  · have hcont : ∀ᶠ c in 𝓝 a, c ∈ Ioo (-(1 / 2) : ℝ) 0 ∧ 0 < β + k * c :=
      Filter.Eventually.and (isOpen_Ioo.mem_nhds ha)
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_mem
          (isOpen_Ioi.mem_nhds hb))
    filter_upwards [hcont] with c hc
    have h := termHeight_neg_left (a := -c) ⟨by linarith [hc.1.2], by linarith [hc.1.1]⟩
      (β + k * c)
    rw [neg_neg, abs_of_pos hc.2] at h
    simp only [lineHeight, Pi.sub_apply]
    rw [h, show -k * -c = k * c by ring]

/-- The derivative, also across the axis away from the origin. -/
theorem hasDerivAt_lineHeight (ha : a ∈ Ioo (-(1 / 2) : ℝ) 1) (h : 0 < a ∨ β + k * a ≠ 0) :
    HasDerivAt (lineHeight k β) (lineSlope k β a) a := by
  have hleft : ∀ c ∈ Ioo (-(1 / 2) : ℝ) 0, β + k * c ≠ 0 →
      HasDerivAt (lineHeight k β) (lineSlope k β c) c := fun c hc hc' => by
    rcases lt_or_gt_of_ne hc' with hb | hb
    · refine ((hasDerivAt_lineHeight_left (k := -k) (β := -β) hc (by linarith)).congr_deriv
        (lineSlope_neg ⟨hc.1, by linarith [hc.2]⟩ (.inr hc'))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hc] with e he using (lineHeight_neg he).symm
    · exact hasDerivAt_lineHeight_left hc hb
  rcases lt_trichotomy a 0 with h0 | rfl | h0
  · exact hleft a ⟨ha.1, h0⟩ (h.resolve_left h0.not_gt)
  · have hb := h.resolve_left (lt_irrefl _)
    have hev : ∀ᶠ c in 𝓝 (0 : ℝ), c ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧ β + k * c ≠ 0 :=
      Filter.Eventually.and (isOpen_Ioo.mem_nhds (by norm_num))
        ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually_mem
          (isOpen_ne.mem_nhds hb))
    obtain ⟨l, u, ⟨hl, hu⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hev
    have hd : ∀ c ∈ Ioo l u, c ≠ 0 → HasDerivAt (lineHeight k β) (lineSlope k β c) c :=
      fun c hc hc0 => by
        obtain ⟨hm, hb'⟩ := hsub hc
        rcases lt_or_gt_of_ne hc0 with h0 | h0
        · exact hleft c ⟨hm.1, h0⟩ hb'
        · exact hasDerivAt_lineHeight_strip h0 (by linarith [hm.2])
    have hf : ContinuousAt (lineHeight k β) 0 :=
      (continuousOn_termHeight.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        ⟨by norm_num, mem_univ _⟩)).comp (f := fun c : ℝ => (c, β + k * c))
          (by fun_prop : Continuous fun c : ℝ => (c, β + k * c)).continuousAt
    have hg : ContinuousAt (lineSlope k β) 0 := (hasDerivAt_lineSlope ha h).continuousAt
    have hR := hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 u)
      (fun c hc => (hd c ⟨hl.trans hc.1, hc.2⟩ hc.1.ne').differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsGT hu) ((tendsto_inf_left hg).congr' (by
        filter_upwards [Ioo_mem_nhdsGT hu] with c hc
          using (hd c ⟨hl.trans hc.1, hc.2⟩ hc.1.ne').deriv.symm))
    have hL := hasDerivWithinAt_Iic_of_tendsto_deriv (s := Ioo l 0)
      (fun c hc => (hd c ⟨hc.1, hc.2.trans hu⟩ hc.2.ne).differentiableAt.differentiableWithinAt)
      hf.continuousWithinAt (Ioo_mem_nhdsLT hl) ((tendsto_inf_left hg).congr' (by
        filter_upwards [Ioo_mem_nhdsLT hl] with c hc
          using (hd c ⟨hc.1, hc.2.trans hu⟩ hc.2.ne).deriv.symm))
    simpa using hL.union hR
  · exact hasDerivAt_lineHeight_strip h0 ha.2

end VolumeConjecture.Expansion

end
