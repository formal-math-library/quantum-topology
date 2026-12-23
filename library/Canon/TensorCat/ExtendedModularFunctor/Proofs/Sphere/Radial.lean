/-
Radial scalings of the plane, the identity far out.
-/
import Canon.Lemmas.RibbonGraph.SmoothStep
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv

/-!
# Radial scalings

For `0 < a ≤ 1` a map of the plane which multiplies by `a` on the disc of radius `6 / 5`, keeps
every ray and fixes the points from the radius `2` on; it is a diffeomorphism.

## Main definitions

* `BordismPresentation.ModularFunctor.radialScale`.

## Main results

* `BordismPresentation.ModularFunctor.bijective_radialScale`,
  `injective_fderiv_radialScale`.
-/

open scoped ContDiff RealInnerProductSpace
open Set RibbonGraphB

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The factor of the scaling at the square radius `q`. -/
def radialShare (a q : ℝ) : ℝ :=
  a + (1 - a) * smoothStep (36 / 25) 4 q

/-- The scaling by `a` near the origin, the identity from the radius `2` on. -/
def radialScale (a : ℝ) (v : ℂ) : ℂ :=
  radialShare a (‖v‖ ^ 2) • v

theorem contDiff_radialShare : ContDiff ℝ ∞ fun p : ℝ × ℝ => radialShare p.1 p.2 :=
  contDiff_fst.add ((contDiff_const.sub contDiff_fst).mul
    ((contDiff_smoothStep _ _).comp contDiff_snd))

theorem contDiff_radialScale : ContDiff ℝ ∞ fun p : ℝ × ℂ => radialScale p.1 p.2 :=
  (contDiff_radialShare.comp
    (contDiff_fst.prodMk ((contDiff_norm_sq ℝ).comp contDiff_snd))).smul contDiff_snd

theorem radialShare_pos {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (q : ℝ) : 0 < radialShare a q := by
  have := smoothStep_nonneg (36 / 25 : ℝ) 4 q
  unfold radialShare
  nlinarith

theorem monotone_radialShare {a : ℝ} (ha1 : a ≤ 1) : Monotone (radialShare a) := fun p q h => by
  have := monotone_smoothStep (show (36 / 25 : ℝ) < 4 by norm_num) h
  unfold radialShare
  nlinarith

/-- On the small disc it multiplies by `a`. -/
theorem radialScale_of_le {a : ℝ} {v : ℂ} (h : ‖v‖ ≤ 6 / 5) : radialScale a v = a • v := by
  rw [radialScale, radialShare,
    smoothStep_of_le (by norm_num) (by nlinarith [norm_nonneg v]), mul_zero, add_zero]

/-- Far out it is the identity. -/
theorem radialScale_of_ge (a : ℝ) {v : ℂ} (h : 2 ≤ ‖v‖) : radialScale a v = v := by
  rw [radialScale, radialShare, smoothStep_of_ge (by norm_num) (by nlinarith), mul_one,
    add_sub_cancel, one_smul]

theorem radialScale_one (v : ℂ) : radialScale 1 v = v := by
  rw [radialScale, radialShare, sub_self, zero_mul, add_zero, one_smul]

theorem bijective_radialScale {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    Function.Bijective (radialScale a) := by
  have hm := monotone_radialShare ha1
  have hp := radialShare_pos ha ha1
  have hnorm : ∀ v, ‖radialScale a v‖ = radialShare a (‖v‖ ^ 2) * ‖v‖ := fun v => by
    rw [radialScale, norm_smul, Real.norm_of_nonneg (hp _).le]
  refine ⟨fun v w h => ?_, fun w => ?_⟩
  · have e : ‖v‖ = ‖w‖ := by
      have he := (hnorm v).symm.trans ((congrArg norm h).trans (hnorm w))
      rcases lt_trichotomy ‖v‖ ‖w‖ with hl | hl | hl
      · have := hm (pow_le_pow_left₀ (norm_nonneg v) hl.le 2)
        have := hp (‖v‖ ^ 2)
        nlinarith [norm_nonneg v]
      · exact hl
      · have := hm (pow_le_pow_left₀ (norm_nonneg w) hl.le 2)
        have := hp (‖w‖ ^ 2)
        nlinarith [norm_nonneg w]
    unfold radialScale at h
    rw [e] at h
    exact smul_right_injective ℂ (hp _).ne' h
  · by_cases hw : w = 0
    · exact ⟨0, by rw [hw, radialScale, smul_zero]⟩
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    set N := ‖w‖ / a
    have hN : (0 : ℝ) ≤ N := by positivity
    have hc : Continuous fun r : ℝ => radialShare a (r ^ 2) * r := by
      have := (contDiff_radialShare.comp
        ((contDiff_const (c := a)).prodMk (contDiff_id.pow 2 : ContDiff ℝ ∞ fun r : ℝ => r ^ 2))
        ).continuous
      exact this.mul continuous_id
    have hlow : ∀ q, a ≤ radialShare a q := fun q => by
      have := smoothStep_nonneg (36 / 25 : ℝ) 4 q
      unfold radialShare
      nlinarith
    obtain ⟨r, ⟨hr0, -⟩, hr⟩ := intermediate_value_Icc hN hc.continuousOn
      (show ‖w‖ ∈ Icc (radialShare a (0 ^ 2) * 0) (radialShare a (N ^ 2) * N) by
        refine ⟨by simp, ?_⟩
        calc ‖w‖ = a * N := by simp only [N]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_right (hlow _) hN)
    replace hr : radialShare a (r ^ 2) * r = ‖w‖ := hr
    refine ⟨(r / ‖w‖) • w, ?_⟩
    have hn : ‖(r / ‖w‖) • w‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr0 hwn.le), div_mul_cancel₀ _ hwn.ne']
    rw [radialScale, hn, smul_smul,
      show radialShare a (r ^ 2) * (r / ‖w‖) = 1 by rw [← mul_div_assoc, hr, div_self hwn.ne'],
      one_smul]

theorem injective_fderiv_radialScale {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (v : ℂ) :
    Function.Injective (fderiv ℝ (radialScale a) v) := by
  have hg : ContDiff ℝ ∞ (radialShare a) :=
    contDiff_radialShare.comp (contDiff_const.prodMk contDiff_id)
  set g := radialShare a (‖v‖ ^ 2)
  set g' := deriv (radialShare a) (‖v‖ ^ 2)
  have hg0 : 0 < g := radialShare_pos ha ha1 _
  have hg' : 0 ≤ g' := (monotone_radialShare ha1).deriv_nonneg
  have hd : HasFDerivAt (radialScale a)
      (g • ContinuousLinearMap.id ℝ ℂ +
        (g' • (2 • innerSL ℝ v)).smulRight v) v :=
    ((hg.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt v
      (hasStrictFDerivAt_norm_sq v).hasFDerivAt).fun_smul (hasFDerivAt_id v)
  rw [hd.fderiv]
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have e : g • w + (g' * (2 * ⟪v, w⟫)) • v = 0 := by simpa [mul_add] using hw
  have h0 : (g + g' * (2 * ‖v‖ ^ 2)) * ⟪v, w⟫ = 0 := by
    have := congrArg (fun u => ⟪v, u⟫) e
    simp only [inner_add_right, inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq] at this
    linear_combination this
  have h1 : ⟪v, w⟫ = 0 :=
    (mul_eq_zero.1 h0).resolve_left (by positivity)
  rw [h1, mul_zero, mul_zero, zero_smul, add_zero] at e
  exact (smul_eq_zero.1 e).resolve_left hg0.ne'

end BordismPresentation.ModularFunctor

end
