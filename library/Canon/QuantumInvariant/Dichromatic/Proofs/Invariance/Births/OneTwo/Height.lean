/-
The height of a birth of indices one and two over the plane.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Node
import Canon.Bridge.Proofs.Kirby.DottedStraighten.Coordinates
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic

/-!
# The height of a birth over the plane

Both functions of a birth of indices one and two depend on the second complex coordinate only
through its squared length `Q`.  The born function rises with `Q`, as the cut-off is flat enough,
and over a plane coordinate greater than one it rises with that coordinate.

## Main definitions

* `HandleCalculus.planeHeight p Q`: the born function at the plane point `p` and `Q`.

## Main results

* `HandleCalculus.birthHeight_join`, `HandleCalculus.birthFlat_join`.
* `HandleCalculus.deriv_smoothTransition_le`: the slope of the transition is at most eight.
* `HandleCalculus.strictMonoOn_planeHeight`, `HandleCalculus.planeHeight_mk_strictMonoOn`.
-/

noncomputable section

open Set Filter Real
open Kirby Kirby.Straightening
open scoped ContDiff Topology

namespace HandleCalculus

/-- The slope of the smooth transition is at most eight. -/
theorem deriv_smoothTransition_le (x : ℝ) : deriv smoothTransition x ≤ 8 := by
  rcases le_or_gt x 0 with h0 | h0
  · have h : IsLocalMin smoothTransition x := Eventually.of_forall fun y => by
      rw [smoothTransition.zero_of_nonpos h0]
      exact smoothTransition.nonneg y
    rw [h.deriv_eq_zero]
    norm_num
  rcases le_or_gt 1 x with h1 | h1
  · have h : IsLocalMax smoothTransition x := Eventually.of_forall fun y => by
      rw [smoothTransition.one_of_one_le h1]
      exact smoothTransition.le_one y
    rw [h.deriv_eq_zero]
    norm_num
  -- between zero and one
  have he : ∀ y, 0 < y → HasDerivAt expNegInvGlue (expNegInvGlue y / y ^ 2) y := fun y hy => by
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y
    refine (h.congr_of_eventuallyEq (.of_forall fun z => by simp)).congr_deriv ?_
    simp [div_eq_mul_inv, mul_comm]
  have hexp : ∀ y, 0 < y → expNegInvGlue y = exp (-y⁻¹) := fun y hy => by
    simp [expNegInvGlue, hy.not_ge]
  set a := expNegInvGlue x with ha
  set b := expNegInvGlue (1 - x) with hb
  have hxc : 0 < 1 - x := sub_pos.2 h1
  have hapos : 0 < a := expNegInvGlue.pos_of_pos h0
  have hbpos : 0 < b := expNegInvGlue.pos_of_pos hxc
  have hb' : HasDerivAt (fun y => expNegInvGlue (1 - y)) (-(b / (1 - x) ^ 2)) x :=
    ((he _ hxc).comp x ((hasDerivAt_id x).const_sub 1)).congr_deriv (by simp [b])
  have hd : deriv smoothTransition x =
      a * b / (a + b) ^ 2 * (1 / x ^ 2 + 1 / (1 - x) ^ 2) := by
    refine (((he x h0).div ((he x h0).add hb')
      (show a + b ≠ 0 from (add_pos hapos hbpos).ne')).congr_deriv ?_).deriv
    simp only [Pi.add_apply]
    show (a / x ^ 2 * (a + b) - a * (a / x ^ 2 + -(b / (1 - x) ^ 2))) / (a + b) ^ 2 = _
    field_simp
    ring
  -- the product of the larger inverse square with the smaller share
  have key : ∀ y, 0 < y → y ≤ 1 / 2 → ∀ c d, c = expNegInvGlue y → d = expNegInvGlue (1 - y) →
      c * d / (c + d) ^ 2 * (1 / y ^ 2 + 1 / (1 - y) ^ 2) ≤ 8 := by
    intro y hy hy' c d hc hd
    have hyc : 0 < 1 - y := by linarith
    have hcpos : 0 < c := hc ▸ expNegInvGlue.pos_of_pos hy
    have hdpos : 0 < d := hd ▸ expNegInvGlue.pos_of_pos hyc
    have h2 : 1 / (1 - y) ^ 2 ≤ 1 / y ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hy.le (by linarith) 2)
    have h3 : c * d / (c + d) ^ 2 ≤ c / d := by
      rw [div_le_div_iff₀ (by positivity) hdpos, mul_assoc]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hcpos.le
    have h4 : c / d ≤ exp 2 * exp (-y⁻¹) := by
      rw [div_le_iff₀ hdpos, hc, hd, hexp y hy, hexp _ hyc, ← exp_add, ← exp_add,
        exp_le_exp]
      have : (1 - y)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hyc two_pos]
        linarith
      linarith
    have h5 : exp (-y⁻¹) * (1 / y ^ 2) ≤ 4 * exp (-2) := by
      set z := y⁻¹ with hz
      have hz0 : 0 ≤ z := inv_nonneg.2 hy.le
      have h6 : z / 2 ≤ exp (z / 2 - 1) := by linarith [add_one_le_exp (z / 2 - 1)]
      have h7 : (z / 2) ^ 2 ≤ exp (z - 2) := by
        refine (pow_le_pow_left₀ (by linarith) h6 2).trans_eq ?_
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [show 1 / y ^ 2 = z ^ 2 by rw [hz, inv_pow, one_div]]
      calc exp (-z) * z ^ 2 = 4 * (exp (-z) * (z / 2) ^ 2) := by ring
        _ ≤ 4 * (exp (-z) * exp (z - 2)) := by gcongr
        _ = 4 * exp (-2) := by rw [← exp_add]; ring_nf
    calc c * d / (c + d) ^ 2 * (1 / y ^ 2 + 1 / (1 - y) ^ 2)
        ≤ exp 2 * exp (-y⁻¹) * (1 / y ^ 2 + 1 / y ^ 2) :=
          mul_le_mul (h3.trans h4) (by linarith) (by positivity) (by positivity)
      _ = 2 * exp 2 * (exp (-y⁻¹) * (1 / y ^ 2)) := by ring
      _ ≤ 2 * exp 2 * (4 * exp (-2)) := by gcongr
      _ = 8 := by
        rw [show 2 * exp 2 * (4 * exp (-2)) = 8 * (exp 2 * exp (-2)) by ring, ← exp_add]
        norm_num
  rw [hd]
  rcases le_or_gt x (1 / 2) with hx | hx
  · exact key x h0 hx a b ha hb
  · have h := key (1 - x) hxc (by linarith) b a hb (by rw [ha, sub_sub_cancel])
    rw [sub_sub_cancel] at h
    calc a * b / (a + b) ^ 2 * (1 / x ^ 2 + 1 / (1 - x) ^ 2)
        = b * a / (b + a) ^ 2 * (1 / (1 - x) ^ 2 + 1 / x ^ 2) := by ring
      _ ≤ 8 := h

/-- The born function at a point of the plane and a squared length of the other coordinate. -/
def planeHeight (p : ℂ) (Q : ℝ) : ℝ :=
  p.re ^ 3 / 3 + p.re - p.im ^ 2 + Q -
    2 * smoothTransition (2 - (‖p‖ ^ 2 + Q) / 1024) * p.re

/-- The born function through the plane height. -/
theorem birthHeight_join (p w : ℂ) : Cerf.birthHeight (join p w) = planeHeight p (‖w‖ ^ 2) := by
  rw [Cerf.birthHeight, Cerf.birthCutoff, norm_sq_join, planeHeight, Cerf.birthFlat,
    Complex.sq_norm w, Complex.normSq_apply]
  simp [Straightening.join]
  ring

/-- The function without a critical point in the plane coordinate. -/
theorem birthFlat_join (p w : ℂ) :
    Cerf.birthFlat (join p w) = p.re ^ 3 / 3 + p.re - p.im ^ 2 + ‖w‖ ^ 2 := by
  rw [Cerf.birthFlat, Complex.sq_norm, Complex.normSq_apply]
  simp [Straightening.join]
  ring

/-- Near the origin the cut-off is one. -/
theorem planeHeight_of_le {p : ℂ} {Q : ℝ} (h : ‖p‖ ^ 2 + Q ≤ 1024) :
    planeHeight p Q = p.re ^ 3 / 3 - p.re - p.im ^ 2 + Q := by
  rw [planeHeight, smoothTransition.one_of_one_le (by linarith)]
  ring

/-- Far out the cut-off is zero. -/
theorem planeHeight_of_ge {p : ℂ} {Q : ℝ} (h : 2048 ≤ ‖p‖ ^ 2 + Q) :
    planeHeight p Q = p.re ^ 3 / 3 + p.re - p.im ^ 2 + Q := by
  rw [planeHeight, smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- The plane height is smooth. -/
theorem contDiff_planeHeight : ContDiff ℝ ∞ fun v : ℂ × ℝ => planeHeight v.1 v.2 := by
  have hre : ContDiff ℝ ∞ fun v : ℂ × ℝ => v.1.re := Complex.reCLM.contDiff.comp contDiff_fst
  have him : ContDiff ℝ ∞ fun v : ℂ × ℝ => v.1.im := Complex.imCLM.contDiff.comp contDiff_fst
  exact ((((hre.pow 3).div_const 3).add hre).sub (him.pow 2) |>.add contDiff_snd).sub
    ((contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.sub
      ((((contDiff_norm_sq ℝ).comp contDiff_fst).add contDiff_snd).div_const _)))).mul hre)

/-- The derivative along the squared length. -/
theorem hasDerivAt_planeHeight (p : ℂ) (Q : ℝ) :
    HasDerivAt (planeHeight p)
      (1 + p.re * deriv smoothTransition (2 - (‖p‖ ^ 2 + Q) / 1024) / 512) Q := by
  have h := ((smoothTransition.contDiffAt.differentiableAt (n := 1) one_ne_zero).hasDerivAt.comp Q
    ((((hasDerivAt_id' Q).const_add (‖p‖ ^ 2)).div_const 1024).const_sub 2)).const_mul (2 : ℝ)
  refine (((hasDerivAt_id' Q).const_add (p.re ^ 3 / 3 + p.re - p.im ^ 2)).sub
    (h.mul_const p.re)).congr_deriv ?_
  ring

/-- The born function rises with the squared length, also in the directions not cut off. -/
theorem deriv_planeHeight_pos {p : ℂ} {Q : ℝ} (hQ : 0 ≤ Q) :
    0 < 1 + p.re * deriv smoothTransition (2 - (‖p‖ ^ 2 + Q) / 1024) / 512 := by
  set d := deriv smoothTransition (2 - (‖p‖ ^ 2 + Q) / 1024)
  have hd0 : 0 ≤ d := smoothTransition.monotone.deriv_nonneg
  have hd8 : d ≤ 8 := deriv_smoothTransition_le _
  rcases le_or_gt 0 p.re with hp | hp
  · positivity
  rcases le_or_gt 2116 (‖p‖ ^ 2 + Q) with hfar | hnear
  · have hd : d = 0 := by
      have h : IsLocalMin smoothTransition (2 - (‖p‖ ^ 2 + Q) / 1024) :=
        Eventually.of_forall fun y => by
          rw [smoothTransition.zero_of_nonpos
            (show 2 - (‖p‖ ^ 2 + Q) / 1024 ≤ 0 by linarith)]
          exact smoothTransition.nonneg y
      exact h.deriv_eq_zero
    simp [hd]
  · have hre : -46 ≤ p.re := by
      have := Complex.abs_re_le_norm p
      nlinarith [abs_le.1 this, norm_nonneg p]
    nlinarith [mul_le_mul_of_nonpos_left hd8 hp.le]

/-- The born function rises strictly with a nonnegative squared length. -/
theorem strictMonoOn_planeHeight (p : ℂ) : StrictMonoOn (planeHeight p) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun Q _ => (hasDerivAt_planeHeight p Q).continuousAt.continuousWithinAt) fun Q hQ => by
      rw [(hasDerivAt_planeHeight p Q).deriv]
      exact deriv_planeHeight_pos (interior_subset hQ)

/-- The derivative along the first plane coordinate. -/
theorem hasDerivAt_planeHeight_mk (x y Q : ℝ) :
    HasDerivAt (fun x => planeHeight ⟨x, y⟩ Q)
      (x ^ 2 + 1 - 2 * smoothTransition (2 - (x ^ 2 + y ^ 2 + Q) / 1024) +
        x ^ 2 * deriv smoothTransition (2 - (x ^ 2 + y ^ 2 + Q) / 1024) / 256) x := by
  have hσ := (smoothTransition.contDiffAt.differentiableAt (n := 1) one_ne_zero).hasDerivAt.comp x
    ((((((hasDerivAt_id' x).pow 2).add_const (y ^ 2)).add_const Q).div_const 1024).const_sub
      (2 : ℝ))
  have h := (((((hasDerivAt_id' x).pow 3).div_const 3).add (hasDerivAt_id' x)).sub_const
    (y ^ 2) |>.add_const Q).sub ((hσ.const_mul (2 : ℝ)).mul (hasDerivAt_id' x))
  refine (h.congr_of_eventuallyEq (.of_forall fun z => ?_)).congr_deriv ?_
  · simp only [planeHeight, Complex.sq_norm, Complex.normSq_apply, Pi.add_apply, Pi.sub_apply,
      Pi.mul_apply, Function.comp_apply, Pi.pow_apply]
    ring_nf
  · simp
    ring

/-- Beyond one the born function rises strictly with the first coordinate. -/
theorem planeHeight_mk_strictMonoOn (y Q : ℝ) :
    StrictMonoOn (fun x => planeHeight ⟨x, y⟩ Q) (Ici 1) :=
  strictMonoOn_of_deriv_pos (convex_Ici 1)
    (fun x _ => (hasDerivAt_planeHeight_mk x y Q).continuousAt.continuousWithinAt) fun x hx => by
      rw [interior_Ici, mem_Ioi] at hx
      rw [(hasDerivAt_planeHeight_mk x y Q).deriv]
      have h1 := smoothTransition.le_one (2 - (x ^ 2 + y ^ 2 + Q) / 1024)
      have h2 : 0 ≤ deriv smoothTransition (2 - (x ^ 2 + y ^ 2 + Q) / 1024) :=
        smoothTransition.monotone.deriv_nonneg
      nlinarith [mul_nonneg (sq_nonneg x) h2, one_lt_pow₀ hx two_ne_zero]

/-- At one the born function is negative below the squared length one half. -/
theorem planeHeight_one_neg (y : ℝ) {Q : ℝ} (hQ : Q < 1 / 2) : planeHeight ⟨1, y⟩ Q < 0 := by
  have hn : ‖(⟨1, y⟩ : ℂ)‖ ^ 2 = 1 + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rcases le_or_gt (1 + y ^ 2 + Q) 1024 with h | h
  · rw [planeHeight_of_le (by linarith)]
    simp only
    nlinarith [sq_nonneg y]
  · simp only [planeHeight, hn]
    nlinarith [smoothTransition.nonneg (2 - (1 + y ^ 2 + Q) / 1024)]

/-- Between zero and one the born function is negative on the plane. -/
theorem planeHeight_zero_neg {p : ℂ} (h0 : 0 < p.re) (h1 : p.re ≤ 1) : planeHeight p 0 < 0 := by
  have hn : ‖p‖ ^ 2 = p.re ^ 2 + p.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rcases le_or_gt (‖p‖ ^ 2 + 0) 1024 with h | h
  · rw [planeHeight_of_le h]
    nlinarith [sq_nonneg p.im, mul_pos h0 h0, mul_le_of_le_one_left h0.le h1]
  · rw [planeHeight]
    nlinarith [smoothTransition.nonneg (2 - (‖p‖ ^ 2 + 0) / 1024), mul_le_of_le_one_left h0.le h1]

/-- Left of the axis the born function is nonnegative on the plane only near the point `-1`. -/
theorem near_of_planeHeight_zero_nonneg {p : ℂ} (h0 : p.re ≤ 0) (h : 0 ≤ planeHeight p 0) :
    -2 < p.re ∧ p.im ^ 2 < 2 := by
  have h1 := smoothTransition.le_one (2 - (‖p‖ ^ 2 + 0) / 1024)
  rw [planeHeight] at h
  have hb : 0 ≤ p.re ^ 3 / 3 - p.re - p.im ^ 2 := by
    nlinarith [mul_nonneg (neg_nonneg.2 h0) (sub_nonneg.2 h1)]
  have hre : -2 < p.re := by
    by_contra! hc
    nlinarith [sq_nonneg p.im, mul_le_mul_of_nonpos_right (show (4 : ℝ) ≤ p.re ^ 2 by nlinarith) h0]
  refine ⟨hre, ?_⟩
  nlinarith [mul_nonneg (sq_nonneg (p.re + 1)) (show (0 : ℝ) ≤ 2 - p.re by linarith)]

end HandleCalculus

end
