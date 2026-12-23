import Canon.Other.Proofs.Lemmas.Skein.LocalModel.ShellWindows
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Neck.Model

/-!
# The middle of the neck

The shell between the radii `1/2` and `2` is stretched onto a thinner shell about the middle sphere
of the neck, and a function of the radius reads it back and is constant near both ends of the neck.

## Main definitions

* `Canon.Neck.stretch`, `Canon.Neck.level`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff RealInnerProductSpace

namespace Canon.Neck

theorem middleRadius_lt_two : middleRadius < 2 := by
  have h := Real.abs_exp_sub_one_sub_id_le (show |(1 / 8 : ℝ)| ≤ 1 by norm_num)
  have := abs_le.1 h
  rw [middleRadius]
  linarith

theorem outerRadius_eq_sq : outerRadius = middleRadius ^ 2 := by
  rw [outerRadius, middleRadius, ← Real.exp_nat_mul]
  norm_num

/-- The radius of the stretched sphere of radius `n`. -/
def stretchRadius (n : ℝ) : ℝ := middleRadius + (middleRadius - 1) * (n - 5 / 4)

/-- The shell stretched radially about the middle sphere. -/
def stretch (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (stretchRadius ‖y‖ / ‖y‖) • y

theorem stretchRadius_pos {n : ℝ} (hn : 0 ≤ n) : 0 < stretchRadius n := by
  have h1 := one_lt_middleRadius
  have h2 := middleRadius_lt_two
  have h3 := mul_nonneg (show 0 ≤ middleRadius - 1 by linarith) hn
  rw [stretchRadius]
  nlinarith

theorem norm_stretch {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    ‖stretch y‖ = stretchRadius ‖y‖ := by
  rw [stretch, norm_smul, Real.norm_of_nonneg
    (div_nonneg (stretchRadius_pos (norm_nonneg y)).le (norm_nonneg y)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hy)]

theorem ne_zero_of_mem_shell {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Skein.Shell.shell) : y ≠ 0 :=
  norm_ne_zero_iff.1 (by linarith [hy.1] : (0 : ℝ) < ‖y‖).ne'

/-- The stretched shell lies strictly between the ends of the neck. -/
theorem stretchRadius_mem {n : ℝ} (hn : n ∈ Ioo (1 / 2 : ℝ) 2) :
    stretchRadius n ∈ Ioo 1 outerRadius := by
  have h1 := one_lt_middleRadius
  rw [stretchRadius, outerRadius_eq_sq]
  exact ⟨by nlinarith [hn.1], by nlinarith [hn.2]⟩

theorem injOn_stretch : InjOn stretch {0}ᶜ := by
  intro x hx y hy h
  have e : ‖x‖ = ‖y‖ := by
    have := congrArg norm h
    rw [norm_stretch hx, norm_stretch hy, stretchRadius, stretchRadius] at this
    have h1 := one_lt_middleRadius
    exact sub_left_injective (mul_left_cancel₀ (by linarith : middleRadius - 1 ≠ 0)
      (add_left_cancel this))
  rw [stretch, stretch, e] at h
  exact smul_right_injective _ (div_ne_zero (stretchRadius_pos (norm_nonneg y)).ne'
    (norm_ne_zero_iff.2 hy)) h

theorem contDiffAt_stretch {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ stretch y :=
  ((contDiffAt_const.add (contDiffAt_const.mul
    ((contDiffAt_norm ℝ hy).sub contDiffAt_const))).div (contDiffAt_norm ℝ hy)
      (norm_ne_zero_iff.2 hy)).smul contDiffAt_id

/-- The derivative of the stretch is positive on every vector. -/
theorem inner_fderiv_stretch_pos {y v : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) (hv : v ≠ 0) :
    0 < ⟪fderiv ℝ stretch y v, v⟫ := by
  set n := ‖y‖ with hn
  set c := middleRadius - (middleRadius - 1) * (5 / 4) with hc
  have hn0 : 0 < n := norm_pos_iff.2 hy
  have hN : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => ‖z‖) ((n⁻¹) • innerSL ℝ y) y := by
    have h := ((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sqrt (pow_ne_zero 2 hn0.ne'))
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv ?_
    ext z
    simp
    ring
  have hF : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) => ((middleRadius - 1) + c * ‖z‖⁻¹) • z)
      (((middleRadius - 1) + c * n⁻¹) • ContinuousLinearMap.id ℝ _ +
        ((c * (-(n ^ 2)⁻¹)) • (n⁻¹ • innerSL ℝ y)).smulRight y) y := by
    refine (((((hasDerivAt_inv hn0.ne').comp_hasFDerivAt y hN).const_mul c).const_add
      (middleRadius - 1)).smul (hasFDerivAt_id y)).congr_fderiv ?_
    simp only [Function.comp_apply, id_eq, hn, smul_smul, mul_assoc]
  rw [(hF.congr_of_eventuallyEq ?_).fderiv]
  · simp only [_root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, inner_add_left,
      real_inner_smul_left, innerSL_apply_apply, smul_eq_mul, real_inner_self_eq_norm_sq]
    have h1 := one_lt_middleRadius
    have hk : 0 < middleRadius - 1 := by linarith
    have hc0 : 0 ≤ c := by
      rw [hc]
      linarith [middleRadius_lt_two]
    have hcs : ⟪y, v⟫ ^ 2 ≤ n ^ 2 * ‖v‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm y v) 2
    have e : (middleRadius - 1 + c * n⁻¹) * ‖v‖ ^ 2 +
        c * -(n ^ 2)⁻¹ * (n⁻¹ * ⟪y, v⟫) * ⟪y, v⟫ =
        (middleRadius - 1) * ‖v‖ ^ 2 + c / n ^ 3 * (n ^ 2 * ‖v‖ ^ 2 - ⟪y, v⟫ ^ 2) := by
      field_simp
      ring
    rw [e]
    exact add_pos_of_pos_of_nonneg (mul_pos hk (pow_pos (norm_pos_iff.2 hv) 2))
      (mul_nonneg (div_nonneg hc0 (by positivity)) (by linarith))
  · filter_upwards [isOpen_compl_singleton.mem_nhds hy] with z hz
    rw [stretch, stretchRadius, hc]
    congr 1
    field_simp [norm_ne_zero_iff.2 hz]
    ring

/-- The stretch preserves the orientation. -/
theorem preservesOrientationAt_stretch {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    PreservesOrientationAt (standardOrientation 3) (standardOrientation 3) stretch y := by
  show PreservesOrientation (differential (𝓡 3) (𝓡 3) stretch y).toLinearMap _ _
  rw [differential, mfderiv_eq_fderiv]
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos]
  set D := fderiv ℝ stretch y
  set F : ℝ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun t =>
    (1 - t) • ContinuousLinearMap.id ℝ _ + t • D
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, (F t).det ≠ 0 := fun t ht h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have h : ⟪F t v, v⟫ = 0 := by
      rw [show F t v = 0 from hv, inner_zero_left]
    simp only [F, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.id_apply, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at h
    have h1 : 0 < ⟪D v, v⟫ := inner_fderiv_stretch_pos hy hv0
    have h2 : (0 : ℝ) < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
    rcases ht.1.eq_or_lt with rfl | h3
    · linarith
    · nlinarith [mul_pos h3 h1, mul_nonneg (sub_nonneg.2 ht.2) h2.le]
  have hcont : Continuous fun t => (F t).det :=
    ContinuousLinearMap.continuous_det.comp (by fun_prop)
  have h0 : (F 0).det = 1 := by
    simp [F, ContinuousLinearMap.det]
  show 0 < D.det
  rw [show D = F 1 by ext1 w; simp [F]]
  by_contra hle
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (F 1).det (F 0).det from ⟨not_lt.1 hle, h0 ▸ zero_le_one⟩)
  exact hne t ht ht0

/-- The affine profile on `[-3/4, 3/4]`, bent to `±1` outside `[-7/8, 7/8]`. -/
def profile (s : ℝ) : ℝ :=
  s + Real.smoothTransition (8 * s - 6) * (1 - s) +
    Real.smoothTransition (-8 * s - 6) * (-1 - s)

theorem contDiff_profile : ContDiff ℝ ∞ profile := by
  unfold profile
  fun_prop

theorem profile_eq_self {s : ℝ} (h : |s| ≤ 3 / 4) : profile s = s := by
  rw [abs_le] at h
  rw [profile, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem profile_of_ge {s : ℝ} (h : 7 / 8 ≤ s) : profile s = 1 := by
  rw [profile, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem profile_of_le {s : ℝ} (h : s ≤ -(7 / 8)) : profile s = -1 := by
  rw [profile, Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ -8 * s - 6 by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem abs_lt_of_profile {s : ℝ} (h : |profile s| < 3 / 4) : |s| < 3 / 4 := by
  by_contra hs
  rw [not_lt] at hs
  have ht := Real.smoothTransition.nonneg (8 * s - 6)
  have ht' := Real.smoothTransition.le_one (8 * s - 6)
  have hu := Real.smoothTransition.nonneg (-8 * s - 6)
  have hu' := Real.smoothTransition.le_one (-8 * s - 6)
  rw [abs_lt] at h
  rcases le_abs'.1 hs with hle | hge
  · rw [profile, Real.smoothTransition.zero_of_nonpos (show 8 * s - 6 ≤ 0 by linarith)] at h
    nlinarith
  · rw [profile, Real.smoothTransition.zero_of_nonpos (show -8 * s - 6 ≤ 0 by linarith)] at h
    nlinarith

/-- The radius read back: it sends the stretched shell to its radius and is constant near the
ends of the neck. -/
def level (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  5 / 4 + profile ((‖v‖ - middleRadius) / (middleRadius - 1))

theorem contDiffAt_level {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ level v :=
  contDiffAt_const.add (contDiff_profile.contDiffAt.comp v
    (((contDiffAt_norm ℝ hv).sub contDiffAt_const).div_const _))

theorem level_stretch {y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ Skein.Shell.shell) :
    level (stretch y) = ‖y‖ := by
  have h1 := one_lt_middleRadius
  rw [level, norm_stretch (ne_zero_of_mem_shell hy), stretchRadius, add_sub_cancel_left,
    mul_div_cancel_left₀ _ (by linarith : middleRadius - 1 ≠ 0),
    profile_eq_self (abs_le.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩)]
  ring

/-- The points of middle level are stretched points of the shell. -/
theorem mem_image_stretch {v : EuclideanSpace ℝ (Fin 3)} (h : level v ∈ Ioo (1 / 2 : ℝ) 2) :
    v ∈ stretch '' Skein.Shell.shell := by
  set s := (‖v‖ - middleRadius) / (middleRadius - 1)
  have h1 := one_lt_middleRadius
  have h2 := middleRadius_lt_two
  have hs : |s| < 3 / 4 := abs_lt_of_profile (abs_lt.2
    ⟨by linarith [(show level v = 5 / 4 + profile s from rfl), h.1],
      by linarith [(show level v = 5 / 4 + profile s from rfl), h.2]⟩)
  rw [abs_lt] at hs
  have hv : stretchRadius (5 / 4 + s) = ‖v‖ := by
    rw [stretchRadius, add_sub_cancel_left,
      mul_div_cancel₀ _ (by linarith : middleRadius - 1 ≠ 0), add_sub_cancel]
  have hpos : 0 < ‖v‖ := hv ▸ stretchRadius_pos (by linarith)
  refine ⟨((5 / 4 + s) / ‖v‖) • v, ?_, ?_⟩
  · show ‖((5 / 4 + s) / ‖v‖) • v‖ ∈ Ioo (1 / 2 : ℝ) 2
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hpos.le),
      div_mul_cancel₀ _ hpos.ne']
    exact ⟨by linarith, by linarith⟩
  · rw [stretch, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hpos.le),
      div_mul_cancel₀ _ hpos.ne', hv, smul_smul,
      div_mul_div_cancel₀ (by linarith : 5 / 4 + s ≠ 0), div_self hpos.ne', one_smul]

/-- Near the inner end the level is constant. -/
theorem level_of_le {v : EuclideanSpace ℝ (Fin 3)}
    (h : ‖v‖ ≤ middleRadius - (middleRadius - 1) * (7 / 8)) : level v = 1 / 4 := by
  have h1 : (0 : ℝ) < middleRadius - 1 := by linarith [one_lt_middleRadius]
  rw [level, profile_of_le (by rw [div_le_iff₀ h1]; linarith)]
  norm_num

/-- Near the outer end the level is constant. -/
theorem level_of_ge {v : EuclideanSpace ℝ (Fin 3)}
    (h : middleRadius + (middleRadius - 1) * (7 / 8) ≤ ‖v‖) : level v = 9 / 4 := by
  have h1 : (0 : ℝ) < middleRadius - 1 := by linarith [one_lt_middleRadius]
  rw [level, profile_of_ge (by rw [le_div_iff₀ h1]; linarith)]
  norm_num

end Canon.Neck

end
