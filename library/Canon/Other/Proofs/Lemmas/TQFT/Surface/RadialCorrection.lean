import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransitionSlope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Making a logarithmic singularity radial

A function `w log ‖z - a‖ + h z` with `h` smooth at `a` can be changed near `a` to one that is
constant on a small circle about `a`, keeps a radial derivative of the sign of `w` near `a`, and
lies on the far side of any given level there.
-/

open Metric Set Filter
open scoped Topology ContDiff

noncomputable section

namespace Canon.Manifold

variable {a : ℂ} {δ w : ℝ} {h : ℂ → ℝ}

/-- The correction for a positive coefficient. -/
theorem exists_radialCorrection_pos (hδ : 0 < δ) (hw : 0 < w)
    (hh : ContDiffOn ℝ ∞ h (ball a δ)) (L : ℝ) :
    ∃ ρ₁ > 0, ∀ ρ₀ ∈ Ioc 0 ρ₁, ∀ r ∈ Ioo 0 ρ₀, ∃ A₀ : ℝ, ∀ A ≤ A₀, ∃ c : ℂ → ℝ,
      (∀ z, z ≠ a → ContDiffAt ℝ ∞ c z) ∧ (∀ z, 2 * ρ₀ ≤ ‖z - a‖ → c z = 0) ∧
      (∀ z, ‖z - a‖ = r → w * Real.log ‖z - a‖ + h z + c z = A) ∧
      ∀ z, z ≠ a → ‖z - a‖ ≤ 2 * ρ₀ →
        fderiv ℝ (fun x ↦ w * Real.log ‖x - a‖ + h x + c x) z ≠ 0 ∧
        w * Real.log ‖z - a‖ + h z + c z < L := by
  set B := closedBall a (δ / 2) with hB
  have hBsub : B ⊆ ball a δ := closedBall_subset_ball (by linarith)
  obtain ⟨H, hH⟩ := (isCompact_closedBall a (δ / 2)).exists_bound_of_continuousOn
    (hh.continuousOn.mono hBsub)
  obtain ⟨M, hM⟩ := (isCompact_closedBall a (δ / 2)).exists_bound_of_continuousOn
    ((hh.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).mono hBsub)
  have hH0 : 0 ≤ H := (norm_nonneg _).trans (hH a (mem_closedBall_self (by linarith)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (mem_closedBall_self (by linarith)))
  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_smoothTransition
  set Q := (1 + 2 * C) * (2 * M) + 1
  have hQ : 0 < Q := by positivity
  refine ⟨min (δ / 4) (min (w / Q) (Real.exp ((L - 3 * H - 1) / w) / 2)), by positivity,
    fun ρ₀ ⟨h0, h1⟩ r ⟨hr, hrρ⟩ ↦ ⟨w * Real.log r + h a, fun A hA ↦ ?_⟩⟩
  simp only [le_min_iff] at h1
  obtain ⟨hρδ, hρw, hρL⟩ := h1
  set K := w * Real.log r + h a - A
  have hK : 0 ≤ K := sub_nonneg.2 hA
  let β : ℝ → ℝ := fun s ↦ Real.smoothTransition (2 - s / ρ₀)
  let ψ : ℝ → ℝ := fun s ↦ Real.smoothTransition ((ρ₀ - s) / (ρ₀ - r))
  let c : ℂ → ℝ := fun z ↦ β ‖z - a‖ * (h a - h z) - K * ψ ‖z - a‖
  have hβ0 : ∀ s, 2 * ρ₀ ≤ s → β s = 0 := fun s hs ↦ Real.smoothTransition.zero_of_nonpos <| by
    rw [sub_nonpos, le_div_iff₀ h0]
    exact hs
  have hψ0 : ∀ s, ρ₀ ≤ s → ψ s = 0 := fun s hs ↦ Real.smoothTransition.zero_of_nonpos <|
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hnorm : ∀ z, z ≠ a → ContDiffAt ℝ ∞ (fun x : ℂ ↦ ‖x - a‖) z := fun z hz ↦
    (contDiffAt_norm ℝ (sub_ne_zero.2 hz)).comp z (contDiffAt_id.sub contDiffAt_const)
  have hhat : ∀ z, ‖z - a‖ ≤ 2 * ρ₀ → ContDiffAt ℝ ∞ h z := fun z hz ↦
    hh.contDiffAt (isOpen_ball.mem_nhds (mem_ball_iff_norm.2 (by linarith)))
  have hc : ∀ z, z ≠ a → ContDiffAt ℝ ∞ c z := fun z hz ↦ by
    have hψ : ContDiffAt ℝ ∞ (fun x : ℂ ↦ ψ ‖x - a‖) z :=
      Real.smoothTransition.contDiffAt.comp z
        (((contDiffAt_const (c := ρ₀)).sub (hnorm z hz)).div_const (ρ₀ - r))
    rcases le_or_gt ‖z - a‖ (2 * ρ₀) with hle | hgt
    · exact ((Real.smoothTransition.contDiffAt.comp z
        ((contDiffAt_const (c := (2 : ℝ))).sub ((hnorm z hz).div_const ρ₀))).mul
        (contDiffAt_const.sub (hhat z hle))).sub (contDiffAt_const.mul hψ)
    · refine ((contDiffAt_const (c := K)).mul hψ).neg.congr_of_eventuallyEq ?_
      filter_upwards [(hnorm z hz).continuousAt.eventually (lt_mem_nhds hgt)] with x hx
      simp [c, hβ0 _ hx.le]
  refine ⟨c, hc, fun z hz ↦ by simp [c, hβ0 _ hz, hψ0 _ (by linarith : ρ₀ ≤ ‖z - a‖)],
    fun z hz ↦ ?_, fun z hz hle ↦ ⟨?_, ?_⟩⟩
  · have hb : β r = 1 := Real.smoothTransition.one_of_one_le <| by
      rw [le_sub_comm, div_le_iff₀ h0]
      linarith
    have hp : ψ r = 1 := Real.smoothTransition.one_of_one_le <| by
      rw [div_self (by linarith)]
    simp only [c, hz, hb, hp, K]
    ring
  · intro hzero
    set v := z - a with hv
    have hv0 : 0 < ‖v‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
    have hzv : a + (1 : ℝ) • v = z := by simp [hv]
    have hG : DifferentiableAt ℝ (fun x ↦ w * Real.log ‖x - a‖ + h x + c x) z :=
      (((contDiffAt_const.mul ((hnorm z hz).log hv0.ne')).add (hhat z hle)).add
        (hc z hz)).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ ↦ a + s • v) v 1 := by
      simpa using ((hasDerivAt_id (1 : ℝ)).smul_const v).const_add a
    have hdh : HasDerivAt (fun s : ℝ ↦ h (a + s • v)) (fderiv ℝ h z v) 1 := by
      have hd := ((hhat z hle).differentiableAt (by simp)).hasFDerivAt
      exact hd.comp_hasDerivAt_of_eq 1 hline hzv.symm
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log s + Real.log ‖v‖) 1 1 := by
      simpa using (Real.hasDerivAt_log one_ne_zero).add_const (Real.log ‖v‖)
    have hsv : HasDerivAt (fun s : ℝ ↦ s * ‖v‖) ‖v‖ 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const ‖v‖
    have hT : ∀ x, HasDerivAt Real.smoothTransition (deriv Real.smoothTransition x) x := fun x ↦
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero x).hasDerivAt
    have hβd : HasDerivAt (fun s : ℝ ↦ β (s * ‖v‖))
        (deriv Real.smoothTransition (2 - ‖v‖ / ρ₀) * -(‖v‖ / ρ₀)) 1 := by
      have := (hT (2 - 1 * ‖v‖ / ρ₀)).comp (1 : ℝ) ((hsv.div_const ρ₀).const_sub 2)
      simpa [β, Function.comp_def] using this
    have hψd : HasDerivAt (fun s : ℝ ↦ ψ (s * ‖v‖))
        (deriv Real.smoothTransition ((ρ₀ - ‖v‖) / (ρ₀ - r)) * (-‖v‖ / (ρ₀ - r))) 1 := by
      have := (hT ((ρ₀ - 1 * ‖v‖) / (ρ₀ - r))).comp (1 : ℝ)
        ((hsv.const_sub ρ₀).div_const (ρ₀ - r))
      simpa [ψ, Function.comp_def] using this
    have htot := ((hlog.const_mul w).add hdh).add
      ((hβd.mul (hdh.const_sub (h a))).sub (hψd.const_mul K))
    have heq : (fun s : ℝ ↦ w * Real.log ‖a + s • v - a‖ + h (a + s • v) + c (a + s • v)) =ᶠ[𝓝 1]
        fun s : ℝ ↦ w * (Real.log s + Real.log ‖v‖) + h (a + s • v) +
          (β (s * ‖v‖) * (h a - h (a + s • v)) - K * ψ (s * ‖v‖)) := by
      filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with s hs
      have hs' : 0 < s := hs
      simp [c, abs_of_pos hs', Real.log_mul hs'.ne' hv0.ne']
    have hder := hG.hasFDerivAt
    rw [hzero, ← hzv] at hder
    have h0' := hder.comp_hasDerivAt (1 : ℝ) hline
    have hu := (htot.congr_of_eventuallyEq heq).unique h0'
    have hva : a + v = z := by simp [hv]
    simp only [one_mul, one_smul, zero_apply, hva] at hu
    have hDh : |fderiv ℝ h z v| ≤ M * (2 * ρ₀) :=
      ((fderiv ℝ h z).le_opNorm v).trans
          (mul_le_mul (hM z (mem_closedBall_iff_norm.2 (by linarith)))
        hle hv0.le hM0)
    have hha : |h a - h z| ≤ M * (2 * ρ₀) := by
      have := Convex.norm_image_sub_le_of_norm_fderiv_le (s := B)
        (fun x hx ↦ ((hh.contDiffAt (isOpen_ball.mem_nhds (hBsub hx))).differentiableAt (by simp)))
        hM (convex_closedBall a (δ / 2)) (mem_closedBall_iff_norm.2 (by linarith : ‖z - a‖ ≤ δ / 2))
        (mem_closedBall_self (by linarith))
      rw [norm_sub_rev a z] at this
      exact this.trans (mul_le_mul_of_nonneg_left hle hM0)
    have hb1 : |deriv Real.smoothTransition (2 - ‖v‖ / ρ₀) * -(‖v‖ / ρ₀)| ≤ C * 2 := by
      rw [abs_mul, abs_neg, abs_of_pos (div_pos hv0 h0)]
      exact mul_le_mul (hC _) ((div_le_iff₀ h0).2 hle) (div_pos hv0 h0).le hC0
    have hψneg : deriv Real.smoothTransition ((ρ₀ - ‖v‖) / (ρ₀ - r)) * (-‖v‖ / (ρ₀ - r)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos Real.smoothTransition.monotone.deriv_nonneg
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    have hβ1 : 0 ≤ β ‖v‖ ∧ β ‖v‖ ≤ 1 :=
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hprod : |deriv Real.smoothTransition (2 - ‖v‖ / ρ₀) * -(‖v‖ / ρ₀) * (h a - h z)| ≤
        C * 2 * (M * (2 * ρ₀)) := by
      rw [abs_mul]
      exact mul_le_mul hb1 hha (abs_nonneg _) (by positivity)
    have hsmall : (1 + 2 * C) * (2 * M) * ρ₀ < w := by
      have := (le_div_iff₀ hQ).1 hρw
      nlinarith
    have hmid : |(1 - β ‖v‖) * fderiv ℝ h z v| ≤ M * (2 * ρ₀) := by
      rw [abs_mul, abs_of_nonneg (by linarith [hβ1.2] : 0 ≤ 1 - β ‖v‖)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hβ1.1])).trans hDh
    have hKψ := mul_nonpos_of_nonneg_of_nonpos hK hψneg
    nlinarith [(abs_le.1 hmid).1, (abs_le.1 hprod).1]
  · have hlog : w * Real.log ‖z - a‖ ≤ L - 3 * H - 1 := by
      rw [← le_div_iff₀' hw, Real.log_le_iff_le_exp (norm_pos_iff.2 (sub_ne_zero.2 hz))]
      linarith
    have hbound : ∀ x, ‖x - a‖ ≤ 2 * ρ₀ → |h x| ≤ H := fun x hx ↦
      hH x (mem_closedBall_iff_norm.2 (by linarith))
    have h1 := abs_le.1 (hbound z hle)
    have h2 := abs_le.1 (hbound a (by simp; linarith))
    have hb : β ‖z - a‖ * (h a - h z) ≤ 2 * H :=
      calc β ‖z - a‖ * (h a - h z) ≤ β ‖z - a‖ * (2 * H) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.smoothTransition.nonneg _)
        _ ≤ 2 * H := mul_le_of_le_one_left (by linarith) (Real.smoothTransition.le_one _)
    have hψ := mul_nonneg hK (Real.smoothTransition.nonneg ((ρ₀ - ‖z - a‖) / (ρ₀ - r)))
    simp only [c, ψ]
    linarith

/-- The correction for either sign: the circle of radius `r` gets any value far enough on the
side of the singularity, and the corrected zone lies on that side of the given level. -/
theorem exists_radialCorrection (hδ : 0 < δ) (hw : w ≠ 0)
    (hh : ContDiffOn ℝ ∞ h (ball a δ)) (L : ℝ) :
    ∃ ρ₁ > 0, ∀ ρ₀ ∈ Ioc 0 ρ₁, ∀ r ∈ Ioo 0 ρ₀, ∃ A₀ : ℝ, ∀ A, 0 ≤ w * (A₀ - A) → ∃ c : ℂ → ℝ,
      (∀ z, z ≠ a → ContDiffAt ℝ ∞ c z) ∧ (∀ z, 2 * ρ₀ ≤ ‖z - a‖ → c z = 0) ∧
      (∀ z, ‖z - a‖ = r → w * Real.log ‖z - a‖ + h z + c z = A) ∧
      ∀ z, z ≠ a → ‖z - a‖ ≤ 2 * ρ₀ →
        fderiv ℝ (fun x ↦ w * Real.log ‖x - a‖ + h x + c x) z ≠ 0 ∧
        0 < w * (L - (w * Real.log ‖z - a‖ + h z + c z)) := by
  rcases hw.lt_or_gt with hneg | hpos
  · obtain ⟨ρ₁, hρ₁, H⟩ := exists_radialCorrection_pos hδ (neg_pos.2 hneg) hh.neg (-L)
    refine ⟨ρ₁, hρ₁, fun ρ₀ h₀ r hr ↦ ?_⟩
    obtain ⟨A₀, hA₀⟩ := H ρ₀ h₀ r hr
    refine ⟨-A₀, fun A hA ↦ ?_⟩
    obtain ⟨c, hc, hc0, hcr, hcd⟩ := hA₀ (-A) (by nlinarith)
    have hfun : (fun x ↦ w * Real.log ‖x - a‖ + h x + -c x) =
        fun x ↦ -(-w * Real.log ‖x - a‖ + -h x + c x) := funext fun x ↦ by ring
    refine ⟨fun z ↦ -c z, fun z hz ↦ (hc z hz).neg, fun z hz ↦ by simp [hc0 z hz],
      fun z hz ↦ ?_, fun z hz hle ↦ ⟨?_, ?_⟩⟩
    · linarith [hcr z hz]
    · rw [hfun, fderiv_fun_neg, neg_ne_zero]
      exact (hcd z hz hle).1
    · refine mul_pos_of_neg_of_neg hneg ?_
      linarith [(hcd z hz hle).2]
  · obtain ⟨ρ₁, hρ₁, H⟩ := exists_radialCorrection_pos hδ hpos hh L
    refine ⟨ρ₁, hρ₁, fun ρ₀ h₀ r hr ↦ ?_⟩
    obtain ⟨A₀, hA₀⟩ := H ρ₀ h₀ r hr
    refine ⟨A₀, fun A hA ↦ ?_⟩
    obtain ⟨c, hc, hc0, hcr, hcd⟩ := hA₀ A (by nlinarith)
    exact ⟨c, hc, hc0, hcr, fun z hz hle ↦
      ⟨(hcd z hz hle).1, mul_pos hpos (sub_pos.2 (hcd z hz hle).2)⟩⟩

end Canon.Manifold
