/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Knot.StereographicParallel
import Canon.PlaneCurve.OblomkovShende.Proofs.Branches.Rotation
import Canon.PlaneCurve.OblomkovShende.Proofs.KnotSide.PlaneLoop
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A link of the sphere swept by a loop of points is a closed braid

The sphere without its pole is `ℝ³`, and the part off the line `X = 0` has the angle of `X` as
angle around the axis.  The point with second coordinate `Y`, `‖Y‖ < 1`, is then drawn in the page
at `pageMap Y`, and `pageMap` is homotopic to the identity through injective maps of small discs.
So a link swept at constant angular speed by a loop of points of the disc is a closure of the
braid of that loop.

## Main results

* `SkeinStructure.PlaneCurve.exists_isClosure_of_sweep`
-/

open scoped Manifold ContDiff Topology
open Metric Complex Braid

noncomputable section

namespace SkeinStructure.PlaneCurve

variable {n k : ℕ}

/-- Where the point with second coordinate `y` is drawn in the page of the angle of its first
coordinate: the height and the logarithm of the radius of its stereographic image. -/
def pageMap (y : ℂ) : ℂ :=
  ((y.re / (1 - y.im) : ℝ) : ℂ) +
    ((Real.log (1 - (y.re * y.re + y.im * y.im)) / 2 - Real.log (1 - y.im) : ℝ) : ℂ) * I

/-- The height of a drawn point. -/
theorem pageMap_re (y : ℂ) : (pageMap y).re = y.re / (1 - y.im) := by
  simp only [pageMap, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- The logarithm of the radius of a drawn point. -/
theorem pageMap_im (y : ℂ) : (pageMap y).im =
    Real.log (1 - (y.re * y.re + y.im * y.im)) / 2 - Real.log (1 - y.im) := by
  simp only [pageMap, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]
  ring

/-- Both quantities under the logarithms are positive on the open disc. -/
theorem one_sub_im_pos {y : ℂ} (hy : ‖y‖ < 1) :
    0 < 1 - y.im ∧ 0 < 1 - (y.re * y.re + y.im * y.im) := by
  have h2 : ‖y‖ ^ 2 < 1 := by nlinarith [norm_nonneg y]
  rw [Complex.sq_norm, Complex.normSq_apply] at h2
  constructor <;> nlinarith [mul_self_nonneg y.re, mul_self_nonneg (1 - y.im)]

/-- The drawing is smooth on the open disc. -/
theorem contDiffOn_pageMap : ContDiffOn ℝ ∞ pageMap (ball 0 1) := by
  intro y hy
  obtain ⟨h1, h2⟩ := one_sub_im_pos (mem_ball_zero_iff.1 hy)
  have hre : ContDiffAt ℝ ∞ (fun z : ℂ => z.re) y := reCLM.contDiff.contDiffAt
  have him : ContDiffAt ℝ ∞ (fun z : ℂ => z.im) y := imCLM.contDiff.contDiffAt
  refine ((ofRealCLM.contDiff.contDiffAt.comp y (hre.div (contDiffAt_const.sub him) h1.ne')).add
    ((ofRealCLM.contDiff.contDiffAt.comp y ((((contDiffAt_const.sub
      ((hre.mul hre).add (him.mul him))).log h2.ne').div_const 2).sub
        ((contDiffAt_const.sub him).log h1.ne'))).mul contDiffAt_const)).contDiffWithinAt

/-- The drawing is injective on the open disc. -/
theorem injOn_pageMap : Set.InjOn pageMap (ball 0 1) := by
  intro y hy y' hy' h
  obtain ⟨h1, h2⟩ := one_sub_im_pos (mem_ball_zero_iff.1 hy)
  obtain ⟨h1', h2'⟩ := one_sub_im_pos (mem_ball_zero_iff.1 hy')
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [pageMap_re, pageMap_re, div_eq_div_iff h1.ne' h1'.ne'] at hre
  rw [pageMap_im, pageMap_im] at him
  have hR : (1 - (y.re * y.re + y.im * y.im)) * (1 - y'.im) ^ 2 =
      (1 - (y'.re * y'.re + y'.im * y'.im)) * (1 - y.im) ^ 2 := by
    refine Real.log_injOn_pos (Set.mem_Ioi.2 (by positivity)) (Set.mem_Ioi.2 (by positivity)) ?_
    rw [Real.log_mul h2.ne' (by positivity), Real.log_mul h2'.ne' (by positivity), Real.log_pow,
      Real.log_pow]
    push_cast
    linarith
  have hb : ((1 - y.im) * (1 - y'.im)) * (y'.im - y.im) = 0 := by
    linear_combination (-1 / 2) * hR + (-1 / 2) * (y.re * (1 - y'.im) + y'.re * (1 - y.im)) * hre
  have hb' : y'.im = y.im := by
    rcases mul_eq_zero.1 hb with h | h
    · exact absurd h (by positivity)
    · linarith
  rw [hb'] at hre
  exact Complex.ext (mul_right_cancel₀ h1.ne' hre) hb'.symm

/-- At the centre the drawing has the identity as derivative. -/
theorem hasStrictFDerivAt_pageMap :
    HasStrictFDerivAt pageMap (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have hre : HasStrictFDerivAt (fun z : ℂ => z.re) reCLM 0 := reCLM.hasStrictFDerivAt
  have him : HasStrictFDerivAt (fun z : ℂ => z.im) imCLM 0 := imCLM.hasStrictFDerivAt
  have h1 := him.const_sub (1 : ℝ)
  have hdiv := hre.mul
    ((hasStrictDerivAt_inv (x := 1 - (0 : ℂ).im) (by simp)).comp_hasStrictFDerivAt (0 : ℂ) h1)
  have hlog := ((((hre.mul hre).add (him.mul him)).const_sub (1 : ℝ)).log
    (by simp)).mul_const (2⁻¹ : ℝ)
  have hI := ((ofRealCLM.hasStrictFDerivAt.comp (0 : ℂ) (hlog.sub (h1.log (by simp)))).mul_const I)
  have key := (ofRealCLM.hasStrictFDerivAt.comp (0 : ℂ) hdiv).add hI
  refine (key.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  · refine ContinuousLinearMap.ext fun z => ?_
    simp [mul_comm I, Complex.re_add_im]
  · simp [pageMap, div_eq_mul_inv]

/-- Loops of points of the unit disc, shrunk by a positive factor at most one and drawn in the
page. -/
theorem IsPlaneLoop.pageMap_mul {A : Type*} {π : Equiv.Perm A} {Y : A → ℝ → ℂ}
    (hY : IsPlaneLoop π Y) (hlt : ∀ a θ, ‖Y a θ‖ < 1) {c : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1) :
    IsPlaneLoop π fun a θ => pageMap ((c : ℂ) * Y a θ) := by
  have hball : ∀ a θ, (c : ℂ) * Y a θ ∈ ball (0 : ℂ) 1 := fun a θ => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.1.le]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hc.2) (hlt a θ)
  refine ⟨fun a => contDiffOn_pageMap.comp_contDiff (contDiff_const.mul (hY.contDiff a)) (hball a),
    fun θ a b h => hY.injective θ a b
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hc.1.ne')
        (injOn_pageMap (hball a θ) (hball b θ) h)),
    fun a θ => by simp only [hY.shift]⟩

/-- Drawing a loop of points of the disc in the page keeps its braid. -/
theorem HasPlaneBraid.pageMap {π : Equiv.Perm (Fin n)} {Y : Fin n → ℝ → ℂ} (hY : IsPlaneLoop π Y)
    (hlt : ∀ a θ, ‖Y a θ‖ < 1) {β : BraidGroup n} (hβ : HasPlaneBraid π Y β) :
    HasPlaneBraid π (fun a θ => pageMap (Y a θ)) β := by
  obtain ⟨δ, hδ, hest⟩ := Metric.eventually_nhds_iff_ball.1
    (hasStrictFDerivAt_pageMap.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num))
  set s : ℝ := min δ 1 / 2 with hs
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 := by have := min_le_right δ 1; linarith
  have hsY : IsPlaneLoop π fun a θ => (s : ℂ) * Y a θ :=
    ⟨fun a => contDiff_const.mul (hY.contDiff a),
      fun θ a b h => hY.injective θ a b (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hs0.ne') h),
      fun a θ => by simp only [hY.shift]⟩
  have hW := hY.pageMap_mul hlt ⟨hs0, hs1⟩
  have e1 : PlaneHomotopic π Y fun a θ => (s : ℂ) * Y a θ := by
    refine .of_segment hY hsY fun u hu θ a b h => hY.injective θ a b ?_
    have hne : ((1 - u : ℝ) : ℂ) + (u : ℂ) * s ≠ 0 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
      nlinarith [hu.1, hu.2, mul_nonneg hu.1 hs0.le]
    refine mul_left_cancel₀ hne ?_
    linear_combination h
  have e2 : PlaneHomotopic π (fun a θ => (s : ℂ) * Y a θ)
      fun a θ => PlaneCurve.pageMap ((s : ℂ) * Y a θ) := by
    refine .of_segment hsY hW fun u hu θ a b h => hsY.injective θ a b ?_
    set x := (s : ℂ) * Y a θ
    set x' := (s : ℂ) * Y b θ
    have hsmall : ∀ v : ℂ, ‖v‖ < 1 → ‖(s : ℂ) * v‖ < δ := fun v hv => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
      nlinarith [min_le_left δ 1, norm_nonneg v]
    have hb := hest (x, x') (by
      rw [Prod.mk_zero_zero, mem_ball_zero_iff, Prod.norm_def]
      exact max_lt (hsmall _ (hlt a θ)) (hsmall _ (hlt b θ)))
    simp only [ContinuousLinearMap.id_apply] at hb
    by_contra hxx
    have he : x - x' = -((u : ℂ) * (PlaneCurve.pageMap x - PlaneCurve.pageMap x' - (x - x'))) := by
      push_cast at h
      linear_combination h
    have hn := congrArg (‖·‖) he
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.1] at hn
    nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hxx), hu.2, hb,
      norm_nonneg (PlaneCurve.pageMap x - PlaneCurve.pageMap x' - (x - x'))]
  have e3 : PlaneHomotopic π (fun a θ => PlaneCurve.pageMap ((s : ℂ) * Y a θ))
      fun a θ => PlaneCurve.pageMap (Y a θ) := by
    set c : ℝ → ℝ := fun u => s + (1 - s) * Real.smoothTransition u
    have hc : ∀ u, c u ∈ Set.Ioc (0 : ℝ) 1 := fun u => by
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      constructor <;> simp only [c] <;> nlinarith
    have hcs : ContDiff ℝ ∞ fun p : ℝ × ℝ => (c p.1 : ℂ) := ofRealCLM.contDiff.comp
      ((contDiff_const.add (contDiff_const.mul Real.smoothTransition.contDiff)).comp contDiff_fst)
    refine ⟨fun u a θ => PlaneCurve.pageMap ((c u : ℂ) * Y a θ), fun a => ?_,
      fun u _ => hY.pageMap_mul hlt (hc u), ?_, ?_⟩
    · refine contDiffOn_pageMap.comp_contDiff (hcs.mul ((hY.contDiff a).comp contDiff_snd))
        fun p => ?_
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc p.1).1.le]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hc p.1).2) (hlt a p.2)
    · simp [c, Real.smoothTransition.zero]
    · simp [c, Real.smoothTransition.one]
  exact ((hβ.of_homotopic e1).of_homotopic e2).of_homotopic e3

/-- A link of the sphere swept at constant angular speed in the angle of the first coordinate by
a loop of points of the unit disc is the image of a closure of the braid of the loop. -/
theorem exists_isClosure_of_sweep {π : Equiv.Perm (Fin n)} {Y : Fin n → ℝ → ℂ}
    (hY : IsPlaneLoop π Y) (hlt : ∀ a θ, ‖Y a θ‖ < 1) {β : BraidGroup n}
    (hβ : HasPlaneBraid π Y β) {b : Fin k → Fin n}
    (hb : ∀ a, ∃! c : Fin k, π.SameCycle (b c) a)
    (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k)
    (hL : ∀ c t, (L c t : EuclideanSpace ℝ (Fin 4)) =
      toReal ((Real.sqrt (1 - ‖Y (b c) (Function.minimalPeriod π (b c) * t)‖ ^ 2) : ℂ) *
          Complex.exp ((Function.minimalPeriod π (b c) * t : ℝ) * Complex.I),
        Y (b c) (Function.minimalPeriod π (b c) * t))) :
    ∃ K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k, IsClosure β K ∧ K.toSphere = L := by
  have hcoord : ∀ (y : ℂ) (θ r : ℝ), toReal ((r : ℂ) * Complex.exp (θ * Complex.I), y) =
      !₂[r * Real.cos θ, r * Real.sin θ, y.re, y.im] := fun y θ r => by
    ext i
    fin_cases i <;> simp [toReal, toRealLinear, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
  obtain ⟨K, hKL, hK⟩ := Knot.Link.exists_toSphere_eq L fun c t h => by
    set y := Y (b c) (Function.minimalPeriod π (b c) * t)
    have h3 : (L c t : EuclideanSpace ℝ (Fin 4)) 3 = 1 := by rw [h]; simp [Knot.spherePole]
    rw [hL, hcoord] at h3
    simp at h3
    linarith [(one_sub_im_pos (hlt (b c) (Function.minimalPeriod π (b c) * t))).1]
  refine ⟨K, (hβ.pageMap hY hlt).isClosure hb K fun c t => ?_, hKL⟩
  rw [hK, hL, hcoord]
  set θ : ℝ := Function.minimalPeriod π (b c) * t
  obtain ⟨h1, h2⟩ := one_sub_im_pos (hlt (b c) θ)
  have hr : Real.exp (PlaneCurve.pageMap (Y (b c) θ)).im =
      Real.sqrt (1 - ‖Y (b c) θ‖ ^ 2) / (1 - (Y (b c) θ).im) := by
    rw [pageMap_im, Real.exp_sub, Real.exp_log h1, Real.exp_half, Real.exp_log h2,
      Complex.sq_norm, Complex.normSq_apply]
  ext i
  fin_cases i <;>
    simp [Knot.stereoProj, ClosedBraid.cyl, pageRadius, pageHeight, hr, pageMap_re] <;> ring

end SkeinStructure.PlaneCurve
