/-
Times and signs of the crossings of the system of the surface of handles.
-/
import Canon.Trisection.Proofs.Flat.Colours

/-!
# Times and signs of the crossings

Where they are seen, a meridian and a parallel run against the first coordinate and a rim from
its lowest point with the second one.  This orders the crossings on these curves and gives their
signs.  The crossing of a meridian with its rim, on the hidden part, is positive.

## Main results

* `HandleCalculus.Flat.exists_meridian_time`, `HandleCalculus.Flat.exists_revRim_time`.
* `HandleCalculus.Flat.isPositivePair_parallel_iff`.
* `HandleCalculus.Flat.isPositivePair_revRim_iff`.
* `HandleCalculus.Flat.isPositivePair_meridian_revRim`.
-/

open Set Function
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Flat

open Canon Canon.SurgeryDiagram
open Canon.RegularFunction (incl unitLoop)
open Canon.Link (planeCross)

variable {n : ℕ} {w : BraidWord (n + 1)} {p q : ℕ} {σ : Fin (p + q) → Fin (codeWord w).length}
  {hσ : Injective σ} {i : Fin (p + q)} {z z' : (surfaceFunction w).ZeroSet}
  {γ : SimpleClosedCurve (𝓡 2) (surfaceFunction w).ZeroSet} {δ : ℝ}

theorem abs_zero_le : |(0 : ℝ)| ≤ 1 / 8 := by norm_num

/-- The meridian is the parallel at distance nought. -/
theorem meridian_eq_parallel_zero (k : Fin (codeWord w).length) :
    ⇑((handledSphere w).meridian k) = ⇑(parallel w k (abs_lt_half abs_zero_le)) :=
  funext fun t => RegularFunction.isEmbedding_incl.injective
    (congrArg (handlePoint w k) (parallelPoint_zero t)).symm

/-- A meeting with the first arc is at a time of the meridian. -/
theorem exists_meridian_time (hv : IsVisible w (incl z))
    (hm : incl z ∈ (charts w σ hσ).alphaArc i) :
    ∃ t ∈ Ioo (0 : ℝ) 1, (handledSphere w).meridian (σ i) t = z ∧
      parallelLevel 0 t < 3 / 8 := by
  rw [meridian_eq_parallel_zero]
  exact exists_parallel_eq hv abs_zero_le hm.1 hm.2.2 (by rw [hm.2.1, mul_zero])

/-- A meeting with the second arc is at a time of the rim from its lowest point. -/
theorem exists_revRim_time (hv : IsVisible w (incl z))
    (hm : incl z ∈ (charts w σ hσ).betaArc i) :
    ∃ s ∈ Ioo (1 / 4 : ℝ) (3 / 4), revRim w (σ i) s = z := by
  obtain ⟨t, ht⟩ := (mem_betaArc_iff (hσ := hσ) hv).1 hm
  set r := Int.fract t
  have hr : (handledSphere w).rim (σ i) r = z := by
    refine Eq.trans ?_ ht
    simpa only [r, Int.fract, mul_one] using
      ((handledSphere w).rim (σ i)).periodic.sub_int_mul_eq ⌊t⌋ (x := t)
  set u := unitLoop r
  have hre := abs_le.1 ((Complex.abs_re_le_norm u).trans_eq (RegularFunction.norm_unitLoop r))
  have him := abs_le.1 ((Complex.abs_im_le_norm u).trans_eq (RegularFunction.norm_unitLoop r))
  have he : incl z = handlePoint w (σ i) (u.re / 2, 0, 1 + u.im / 2) := by rw [← hr]; rfl
  have hX : |u.re / 2| ≤ 5 / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin (2 * π * r) := by
    have hsh := hv.isShown he (by simp only [abs_zero, add_zero]; linarith)
    have hy := hsh.arch_of_ne_zero (show 1 + u.im / 2 ≠ 0 by linarith)
    have h2 := hy.2
    simp only [zero_pow two_ne_zero, add_zero] at h2
    rw [← unitLoop_im]
    linarith
  have h1 : 0 < r := lt_of_le_of_ne (Int.fract_nonneg t) fun e => by
    rw [← e, mul_zero, Real.sin_zero] at hsin
    exact lt_irrefl _ hsin
  have h2 : r < 1 / 2 := by
    by_contra h
    rw [← Real.sin_sub_two_pi] at hsin
    exact hsin.not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by nlinarith [Int.fract_lt_one t, Real.pi_pos]) (by nlinarith [Real.pi_pos]))
  exact ⟨3 / 4 - r, ⟨by linarith, by linarith⟩, by rw [revRim_apply, sub_sub_cancel, hr]⟩

/-- Along a parallel the first coordinate decreases. -/
theorem time_lt_of_coord_fst_lt (hδ : |δ| ≤ 1 / 8) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hys : parallelLevel δ s < 3 / 8) (hyt : parallelLevel δ t < 3 / 8)
    (h : ((charts w σ hσ).coord i (incl (parallel w (σ i) (abs_lt_half hδ) t))).1 <
      ((charts w σ hσ).coord i (incl (parallel w (σ i) (abs_lt_half hδ) s))).1) : s < t := by
  rw [coord_parallel hδ, coord_parallel hδ] at h
  exact lt_of_parallelPoint_lt (abs_lt_half hδ) hs ht hys.le hyt.le (by linarith)

/-- Along the rim from its lowest point the second coordinate increases. -/
theorem time_lt_of_coord_snd_lt {s t : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (h : ((charts w σ hσ).coord i (incl (revRim w (σ i) s))).2 <
      ((charts w σ hσ).coord i (incl (revRim w (σ i) t))).2) : s < t := by
  rw [revRim_apply, revRim_apply, coord_rim, coord_rim] at h
  by_contra hle
  push Not at hle
  have := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2 * π * (3 / 4 - s) by
      nlinarith [Real.pi_pos, hs.2])
    (show 2 * π * (3 / 4 - t) ≤ π by nlinarith [Real.pi_pos, ht.1])
    (show 2 * π * (3 / 4 - s) ≤ 2 * π * (3 / 4 - t) by nlinarith [Real.pi_pos])
  simp only at h
  linarith

variable {o : ManifoldOrientation (𝓡 2) (surfaceFunction w).ZeroSet}
  (C : (surfaceFunction w).LevelCollar)
  (ho : IsOrientationPreserving (o.prod ManifoldOrientation.real) (standardOrientation 3) C.toFun)

include ho in
/-- The signs at a parallel, before and behind. -/
theorem isPositivePair_parallel_iff (hδ : |δ| ≤ 1 / 8) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hy : parallelLevel δ s < 3 / 8) (he : parallel w (σ i) (abs_lt_half hδ) s = γ t)
    (hv : IsVisible w (incl (γ t))) (hm : incl (γ t) ∈ (charts w σ hσ).over i 2) :
    (IsPositivePair (-o) (γ t) (γ.velocity t)
        ((parallel w (σ i) (abs_lt_half hδ)).velocity s) ↔
      0 < (deriv (fun u => (charts w σ hσ).coord i (incl (γ u))) t).2) ∧
    (IsPositivePair (-o) (γ t) ((parallel w (σ i) (abs_lt_half hδ)).velocity s)
        (γ.velocity t) ↔
      (deriv (fun u => (charts w σ hσ).coord i (incl (γ u))) t).2 < 0) := by
  obtain ⟨h1, h2⟩ := deriv_coord_parallel (hσ := hσ) (hδ := hδ) i hs hy
  constructor
  · rw [isPositivePair_iff_coord C ho he.symm hv hm, planeCross, h2, mul_zero, zero_sub,
      ← mul_neg, mul_pos_iff_of_pos_right (neg_pos.2 h1)]
  · rw [← he, isPositivePair_iff_coord (hσ := hσ) (i := i) C ho he (he ▸ hv) (he ▸ hm),
      planeCross, h2, zero_mul, sub_zero]
    exact ⟨fun h => neg_of_mul_pos_right h h1.le, fun h => mul_pos_of_neg_of_neg h1 h⟩

include ho in
/-- The sign at the rim. -/
theorem isPositivePair_revRim_iff {s t : ℝ} (hs : s ∈ Ioo (1 / 4 : ℝ) (3 / 4))
    (he : revRim w (σ i) s = γ t) (hv : IsVisible w (incl (γ t)))
    (hm : incl (γ t) ∈ (charts w σ hσ).over i 2) :
    IsPositivePair (-o) (γ t) ((revRim w (σ i)).velocity s) (γ.velocity t) ↔
      (deriv (fun u => (charts w σ hσ).coord i (incl (γ u))) t).1 < 0 := by
  have hd := (hasDerivAt_const s (0 : ℝ)).prodMk (((Real.hasDerivAt_cos _).comp s
    (((hasDerivAt_id' s).const_sub (3 / 4)).const_mul (2 * π))).const_mul (4 / 5))
  have e : (fun u => (charts w σ hσ).coord i (incl (revRim w (σ i) u))) =
      fun u => ((0 : ℝ), 4 / 5 * Real.cos (2 * π * (3 / 4 - u))) :=
    funext fun u => by rw [revRim_apply, coord_rim]
  rw [← he, isPositivePair_iff_coord (hσ := hσ) (i := i) C ho he (he ▸ hv) (he ▸ hm), e]
  simp only [comp_def] at hd
  rw [hd.deriv, planeCross]
  have hsin : 0 < Real.sin (2 * π * (3 / 4 - s)) := Real.sin_pos_of_pos_of_lt_pi
    (by nlinarith [Real.pi_pos, hs.2]) (by nlinarith [Real.pi_pos, hs.1])
  set v := (deriv (fun u => (charts w σ hσ).coord i (incl (γ u))) t).1
  simp only [zero_mul, zero_sub, Left.neg_pos_iff]
  constructor
  · intro h
    nlinarith [mul_pos hsin Real.pi_pos]
  · intro h
    nlinarith [mul_pos (mul_pos hsin Real.pi_pos) (neg_pos.2 h)]

/-- Upwards the function increases at the lowest point of a rim. -/
theorem fderiv_up_pos_meridian (k : Fin (codeWord w).length) :
    0 < fderiv ℝ (surfaceFun w) (incl ((handledSphere w).meridian k 0))
      (EuclideanSpace.single 2 1) := by
  have hq : meridianDisc (unitLoop 0) = (0, 0, 1 / 2) := by
    rw [show unitLoop 0 = 1 by simp [unitLoop]]
    norm_num [meridianDisc]
  have he : incl ((handledSphere w).meridian k 0) = handlePoint w k (0, 0, 1 / 2) := by
    rw [(handledSphere w).incl_meridian, hq]
    rfl
  have hd : HasDerivAt (fun h' => bump 0 0 h' - h') 8 (1 / 2) := by
    have hy : HasDerivAt (fun h' : ℝ => h' + (0 : ℝ) ^ 2) 1 (1 / 2) :=
      (hasDerivAt_id' (1 / 2 : ℝ)).add_const _
    have hρ : HasDerivAt (fun h' : ℝ => holeDist 0 (h' + (0 : ℝ) ^ 2)) (-1) (1 / 2) :=
      ((((hy.sub_const 1).fun_pow 2).const_add ((0 : ℝ) ^ 2))).congr_deriv (by norm_num)
    have hw := hasDerivAt_weight_rim.comp_of_eq _ hρ (by norm_num [holeDist])
    refine (((hy.fun_mul (hw.const_sub 1)).const_mul (sideCutoff 0)).fun_sub
      (hasDerivAt_id' _)).congr_deriv ?_
    rw [sideCutoff_eq_one (by norm_num), comp_apply,
      show holeDist 0 (1 / 2 + (0 : ℝ) ^ 2) = 1 / 4 by norm_num [holeDist], weight_rim]
    norm_num
  rw [fderiv_up_eq he (by norm_num) (he ▸ handlePoint_mem_handleWindow w k
    ⟨by norm_num, by norm_num⟩) hd]
  norm_num

include ho in
/-- A meridian and its rim cross positively. -/
theorem isPositivePair_meridian_revRim (i : Fin (p + q)) (hσ : Injective σ) :
    IsPositivePair (-o) ((handledSphere w).meridian (σ i) 0)
      (((handledSphere w).meridian (σ i)).velocity 0) ((revRim w (σ i)).velocity 0) := by
  set m := (handledSphere w).meridian (σ i)
  have hq : meridianDisc (unitLoop 0) = (0, 0, 1 / 2) := by
    rw [show unitLoop 0 = 1 by simp [unitLoop]]
    norm_num [meridianDisc]
  have he0 : incl (m 0) = handlePoint w (σ i) (0, 0, 1 / 2) := by
    rw [(handledSphere w).incl_meridian, hq]
    rfl
  have he : m 0 = revRim w (σ i) 0 := RegularFunction.isEmbedding_incl.injective (by
    rw [he0, revRim_apply, sub_zero]
    show handlePoint w (σ i) _ = handlePoint w (σ i) (rimDisc (unitLoop (3 / 4)))
    congr 1
    simp only [rimDisc, unitLoop_re, unitLoop_im,
      show (2 : ℝ) * π * (3 / 4) = π + π / 2 by ring, Real.sin_add, Real.cos_add]
    norm_num)
  have hm : incl (m 0) ∈ (charts w σ hσ).over i 2 :=
    mem_over_of_eq he0 (by norm_num) (by norm_num)
  have hd : 0 < fderiv ℝ (surfaceFunction w).toFun (incl (m 0)) (EuclideanSpace.single 2 1) :=
    fderiv_up_pos_meridian (σ i)
  rw [isPositivePair_iff_of_up C ho he hd]
  obtain ⟨D, hD, hc⟩ := cross_eq_mul he hm
  rw [hc]
  refine mul_neg_of_pos_of_neg hD ?_
  have hW : HasDerivAt (fun u => (meridianDisc (unitLoop u)).2.1)
      (-(2 * π * √(meridianFactor (1 / 2)) / 4)) 0 := by
    have hk : ContDiff ℝ ∞ fun t : ℝ => √(meridianFactor ((1 + Real.cos (2 * π * t)) / 4)) :=
      (contDiff_meridianFactor.comp (by fun_prop)).sqrt fun t => (meridianFactor_pos _).ne'
    have hs : HasDerivAt (fun t => Real.sin (2 * π * t)) (2 * π) 0 :=
      ((Real.hasDerivAt_sin _).comp 0
        (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * π)).congr_deriv (mul_one _))).congr_deriv
        (by simp)
    have e : (fun t => (meridianDisc (unitLoop t)).2.1) =
        fun t => -(Real.sin (2 * π * t) *
          √(meridianFactor ((1 + Real.cos (2 * π * t)) / 4)) / 4) :=
      funext fun t => by simp [meridianDisc, unitLoop_re, unitLoop_im]
    rw [e]
    refine (((hs.fun_mul (hk.differentiable (by simp) 0).hasDerivAt)).div_const 4).fun_neg
      |>.congr_deriv ?_
    norm_num
  have ha := (hW.const_mul (-4 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hb := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (((Real.hasDerivAt_cos _).comp (0 : ℝ)
    (((hasDerivAt_id' (0 : ℝ)).const_sub (3 / 4)).const_mul (2 * π))).const_mul (4 / 5))
  rw [show (fun u => (charts w σ hσ).coord i (incl (m u))) =
      fun u => (-4 * (meridianDisc (unitLoop u)).2.1, (0 : ℝ)) from funext coord_meridian,
    show (fun u => (charts w σ hσ).coord i (incl (revRim w (σ i) u))) =
      fun u => ((0 : ℝ), 4 / 5 * Real.cos (2 * π * (3 / 4 - u))) from
      funext fun u => by rw [revRim_apply, coord_rim]]
  simp only [comp_def] at hb
  rw [ha.deriv, hb.deriv, planeCross, sub_zero,
    show (2 : ℝ) * π * (3 / 4) = π + π / 2 by ring, Real.sin_add]
  simp only [Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
  have hK := Real.sqrt_pos.2 (meridianFactor_pos (1 / 2))
  nlinarith [mul_pos (mul_pos Real.pi_pos Real.pi_pos) hK]

end HandleCalculus.Flat

end
