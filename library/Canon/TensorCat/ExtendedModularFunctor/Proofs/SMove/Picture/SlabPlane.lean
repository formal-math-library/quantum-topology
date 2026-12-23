/-
The coordinates of the slab on the plane of the axes.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.CouponZones

/-!
# The plane of the axes in the slab

Away from the pole of the page the slope of a direction is bounded, so the second coordinate in
the slab is strictly inside the unit interval; the directions near the centre which are below or
steeply above the axis keep away from it.  Along a curve across the page the first coordinate in
the slab moves with the component leaving the page.

## Main results

* `BordismPresentation.ModularFunctor.axis_offRay_of_small`, `latitude_lt_of_small`,
  `abs_pageSlope_le`, `half_add_slabShrink_mem`.
* `BordismPresentation.ModularFunctor.exists_hasDerivAt_slab_first`.
-/

open scoped Manifold ContDiff Topology
open Set Filter RibbonGraphB
open Metric (sphere)
open DGGPR (sqRadius)
open DGGPR.Spanning (sqRadius_smul contDiff_sqRadius)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The square of the length of a point of the page in the coordinates. -/
theorem sqRadius_page (Y Z : ℝ) : sqRadius ((0, Y, Z) : ℝ × ℝ × ℝ) = Y ^ 2 + Z ^ 2 := by
  simp [sqRadius]

/-- The lifted and turned point. -/
theorem pictureTurn_pictureLift {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    pictureTurn (pictureLift v) = (Real.exp (pictureHeight v) / √(sqRadius v)) •
      turnAboutSecond (pictureAngle (pictureHeight v) (pictureLatitude v)) v := by
  have hc : 0 < Real.exp (pictureHeight v) / √(sqRadius v) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (sqRadius_pos hv))
  rw [pictureTurn, logRadius_pictureLift hv, pictureLift, pictureLatitude_smul hc]
  simp only [turnAboutSecond, Prod.smul_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> ring

/-- The first two coordinates see only the direction. -/
theorem pictureSlab_smul {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ × ℝ) :
    (pictureSlab (c • v)).1 = (pictureSlab v).1 ∧
      (pictureSlab (c • v)).2.1 = (pictureSlab v).2.1 := by
  have hD : √(sqRadius (c • v)) - ((c • v).2.1 + (c • v).2.2) / √2 =
      c * (√(sqRadius v) - (v.2.1 + v.2.2) / √2) := by
    rw [sqRadius_smul, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  simp only [pictureSlab, hD]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨by rw [mul_div_mul_left _ _ hc.ne'], ?_⟩
  rw [show (c * v.2.2 - c * v.2.1) / √2 = c * ((v.2.2 - v.2.1) / √2) by ring,
    mul_div_mul_left _ _ hc.ne']

theorem slabShrink_one : slabShrink 1 = 1 / 4 := by
  have := arsinh_ten_pos
  rw [slabShrink, mul_one]
  field_simp

theorem slabShrink_neg (r : ℝ) : slabShrink (-r) = -slabShrink r := by
  simp [slabShrink, neg_div]

/-- Slopes up to `10` stay in the unit interval. -/
theorem half_add_slabShrink_mem {r : ℝ} (hr : |r| ≤ 10) :
    1 / 2 + slabShrink r ∈ Ioo (0 : ℝ) 1 := by
  have hA := arsinh_ten_pos
  have h100 : Real.arsinh (10 * 10) < 2 * Real.arsinh 10 := by
    rw [← Real.sinh_lt_sinh, Real.sinh_arsinh, Real.sinh_two_mul, Real.sinh_arsinh,
      Real.cosh_arsinh]
    nlinarith [Real.lt_sqrt_of_sq_lt (show (10 : ℝ) ^ 2 < 1 + 10 ^ 2 by norm_num)]
  have hk : slabShrink 10 < 1 / 2 := by
    rw [slabShrink, div_lt_iff₀ (by linarith)]
    refine lt_of_lt_of_eq h100 ?_
    ring
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  have u := strictMono_slabShrink.monotone h2
  have l := strictMono_slabShrink.monotone h1
  rw [slabShrink_neg] at l
  exact ⟨by linarith, by linarith⟩

/-- Away from the pole of the page the ray through it is avoided. -/
theorem offRay_of_le {Y Z : ℝ} (h0 : 0 < Y ^ 2 + Z ^ 2)
    (h : Y + Z ≤ 9 / 10 * (√2 * √(Y ^ 2 + Z ^ 2))) : Y < 0 ∨ Z < 0 ∨ Y ≠ Z := by
  by_contra hc
  push Not at hc
  obtain ⟨hY, -, rfl⟩ := hc
  have hn : √2 * √(Y ^ 2 + Y ^ 2) = 2 * Y := by
    rw [← Real.sqrt_mul zero_le_two, show 2 * (Y ^ 2 + Y ^ 2) = (2 * Y) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  rw [hn] at h
  nlinarith

/-- Away from the pole of the page the slope is bounded. -/
theorem abs_pageSlope_le {Y Z : ℝ} (h0 : 0 < Y ^ 2 + Z ^ 2)
    (h : Y + Z ≤ 9 / 10 * (√2 * √(Y ^ 2 + Z ^ 2))) : |pageSlope Y Z| ≤ 10 := by
  set N := √(Y ^ 2 + Z ^ 2)
  have hN : 0 < N := Real.sqrt_pos.2 h0
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hb : |Z - Y| ≤ √2 * N := by
    rw [← Real.sqrt_mul zero_le_two, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (Y + Z)])
  have hd : √2 * N / 10 ≤ √2 * N - (Y + Z) := by linarith
  have hd0 : 0 < √2 * N - (Y + Z) := lt_of_lt_of_le (by positivity) hd
  rw [pageSlope, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  linarith

theorem contDiffAt_turnAngle {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    ContDiffAt ℝ ∞ (fun w => pictureAngle (pictureHeight w) (pictureLatitude w)) v := by
  refine ((contDiffAt_pictureAngle (pictureLift_ne_zero hv)).comp v
    (contDiffAt_pictureLift hv)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hv] with w hw
  rw [Function.comp_apply, logRadius_pictureLift hw, pictureLift,
    pictureLatitude_smul (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (sqRadius_pos hw)))]

/-- **Across the page the first coordinate moves with the component that leaves it.** -/
theorem exists_hasDerivAt_slab_first {c : ℝ → ℝ × ℝ × ℝ} {w : ℝ × ℝ × ℝ} {a φ Y Z : ℝ}
    (hc : HasDerivAt c w a) (h0 : c a ≠ 0)
    (hφ : pictureAngle (pictureHeight (c a)) (pictureLatitude (c a)) = φ)
    (hu : turnAboutSecond φ (c a) = (0, Y, Z))
    (hψ : Real.sin φ * (c a).1 + Real.cos φ * (c a).2.2 = 0 ∨
      ∀ᶠ v in 𝓝 (c a), pictureAngle (pictureHeight v) (pictureLatitude v) = φ)
    (hd : Y + Z ≤ 9 / 10 * (√2 * √(Y ^ 2 + Z ^ 2))) :
    ∃ k > (0 : ℝ), HasDerivAt (fun s => (pictureSlab (pictureTurn (pictureLift (c s)))).1)
      (k * (Real.cos φ * w.1 - Real.sin φ * w.2.2)) a := by
  set ang : ℝ × ℝ × ℝ → ℝ := fun v => pictureAngle (pictureHeight v) (pictureLatitude v)
  set U : ℝ → ℝ × ℝ × ℝ := fun s => turnAboutSecond (ang (c s)) (c s)
  set ψ := deriv (fun s => ang (c s)) a
  have hA : HasDerivAt (fun s => ang (c s)) ψ a :=
    (((contDiffAt_turnAngle h0).differentiableAt (by simp)).comp a
      hc.differentiableAt).hasDerivAt
  have hψ' : ψ * (Real.sin φ * (c a).1 + Real.cos φ * (c a).2.2) = 0 := by
    rcases hψ with h | h
    · rw [h, mul_zero]
    · have : ψ = 0 := hA.unique ((hasDerivAt_const a φ).congr_of_eventuallyEq
        (hc.continuousAt.tendsto.eventually h))
      rw [this, zero_mul]
  have hc1 : HasDerivAt (fun s => (c s).1) w.1 a := by
    simpa [Function.comp_def] using
      (hasFDerivAt_fst (𝕜 := ℝ) (p := c a)).comp_hasDerivAt a hc
  have hc23 : HasDerivAt (fun s => (c s).2) w.2 a := by
    simpa [Function.comp_def] using
      (hasFDerivAt_snd (𝕜 := ℝ) (p := c a)).comp_hasDerivAt a hc
  have hc3 : HasDerivAt (fun s => (c s).2.2) w.2.2 a := by
    simpa [Function.comp_def] using
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (c a).2)).comp_hasDerivAt a hc23
  have hc2 : HasDerivAt (fun s => (c s).2.1) w.2.1 a := by
    simpa [Function.comp_def] using
      (hasFDerivAt_fst (𝕜 := ℝ) (p := (c a).2)).comp_hasDerivAt a hc23
  have hUa : U a = (0, Y, Z) := by simp only [U, ang, hφ, hu]
  have hU1 : HasDerivAt (fun s => (U s).1) (Real.cos φ * w.1 - Real.sin φ * w.2.2) a := by
    refine ((hA.cos.mul hc1).sub (hA.sin.mul hc3)).congr_deriv ?_
    simp only [ang, hφ]
    linear_combination -hψ'
  have hU3 : DifferentiableAt ℝ (fun s => (U s).2.2) a :=
    ((hA.sin.mul hc1).add (hA.cos.mul hc3)).differentiableAt
  have hU2 : DifferentiableAt ℝ (fun s => (U s).2.1) a := hc2.differentiableAt
  have hN : 0 < Y ^ 2 + Z ^ 2 := by
    rw [← sqRadius_page, ← hu, sqRadius_turnAboutSecond]
    exact sqRadius_pos h0
  have hDd : DifferentiableAt ℝ
      (fun s => √(sqRadius (U s)) - ((U s).2.1 + (U s).2.2) / √2) a := by
    refine DifferentiableAt.sub ?_ ((hU2.add hU3).div_const _)
    refine DifferentiableAt.sqrt ?_ (by rw [hUa, sqRadius_page]; exact hN.ne')
    exact ((hU1.differentiableAt.pow 2).add (hU2.pow 2)).add (hU3.pow 2)
  have hDp : 0 < √(Y ^ 2 + Z ^ 2) - (Y + Z) / √2 := by
    rw [sub_pos, div_lt_iff₀ (Real.sqrt_pos.2 two_pos)]
    nlinarith [Real.sqrt_pos.2 hN, Real.sqrt_pos.2 (two_pos (α := ℝ)),
      mul_pos (Real.sqrt_pos.2 (two_pos (α := ℝ))) (Real.sqrt_pos.2 hN)]
  have hg : HasDerivAt
      (fun s => (U s).1 / (√(sqRadius (U s)) - ((U s).2.1 + (U s).2.2) / √2))
      ((Real.cos φ * w.1 - Real.sin φ * w.2.2) / (√(Y ^ 2 + Z ^ 2) - (Y + Z) / √2)) a := by
    refine (hU1.div hDd.hasDerivAt (by rw [hUa, sqRadius_page]; exact hDp.ne')).congr_deriv ?_
    simp only [hUa, sqRadius_page, zero_mul, sub_zero, sq,
      mul_div_mul_right _ _ (by simpa only [sq] using hDp.ne')]
  obtain ⟨K, hK, hk⟩ := hasDerivAt_slabShrink 0
  refine ⟨K / (√(Y ^ 2 + Z ^ 2) - (Y + Z) / √2), div_pos hK hDp, ?_⟩
  refine ((hk.comp_of_eq a hg (by simp [hUa])).const_add (1 / 2)
    |>.congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [hc.continuousAt.tendsto.eventually (isOpen_ne.mem_nhds h0)] with s hs
  rw [pictureTurn_pictureLift hs,
    (pictureSlab_smul (div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (sqRadius_pos hs))) _).1]
  rfl

section Small

variable {a e : ℝ}

theorem axisAngle_nonneg (he : 0 ≤ e) : 0 ≤ axisAngle e :=
  mul_nonneg Real.two_pi_pos.le (div_nonneg (Real.arsinh_nonneg_iff.2 he) bandWidth_pos.le)

theorem axisAngle_neg (e : ℝ) : axisAngle (-e) = -axisAngle e := by
  simp [axisAngle]

theorem axisZ_neg (a e : ℝ) : axisZ (a, -e) = -axisZ (a, e) := by
  simp [axisZ, axisAngle_neg]

/-- Near the centre the first coordinate in the page is at most about the first of the cylinder. -/
theorem axisY_le_of_small (ha : |a| ≤ 9 / 64) (e : ℝ) : axisY (a, e) ≤ 11 / 10 * max a 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)
  have h1 : axisY (a, e) ≤ axisFactor a - 1 := by
    have := mul_le_mul_of_nonneg_left (Real.cos_le_one (axisAngle e)) (axisFactor_pos a).le
    simp only [axisY]
    linarith
  refine h1.trans ?_
  rw [axisFactor]
  rcases le_total a 0 with h | h
  · rw [max_eq_right h]
    nlinarith [Real.sqrt_nonneg (1 + a ^ 2)]
  · rw [max_eq_left h]
    nlinarith [Real.sqrt_nonneg (1 + a ^ 2), (abs_le.1 ha).2]

/-- Near the centre the second coordinate in the page follows the height of the cylinder. -/
theorem axisZ_ge_of_small (ha : 0 ≤ a) (he0 : 0 ≤ e) (he : e ≤ 9 / 64) :
    6 / 5 * e ≤ axisZ (a, e) := by
  have hq : 1 ≤ axisFactor a := by
    have := Real.one_le_sqrt.2 (show 1 ≤ 1 + a ^ 2 by nlinarith [sq_nonneg a])
    rw [axisFactor]
    linarith
  have hθ0 := axisAngle_nonneg he0
  have hθ1 : axisAngle e ≤ 1 / 2 := by
    refine (le_abs_self _).trans ((abs_axisAngle_le e).trans ?_)
    rw [abs_of_nonneg he0]
    nlinarith [Real.pi_lt_d2]
  have hθ : 2 * e ≤ axisAngle e := by
    have hl : e * (64 / 73) ≤ Real.arsinh e := by
      have h1 : 1 + e ≤ e + √(1 + e ^ 2) := by
        linarith [Real.one_le_sqrt.2 (show 1 ≤ 1 + e ^ 2 by nlinarith [sq_nonneg e])]
      have h2 := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + e by linarith)
      have h3 := Real.log_le_log (by linarith) h1
      rw [Real.arsinh]
      refine le_trans (le_trans ?_ h2) h3
      rw [show 1 - (1 + e)⁻¹ = e / (1 + e) by field_simp; ring, le_div_iff₀ (by linarith)]
      nlinarith
    have hb := bandWidth_mem.2
    rw [axisAngle, bandHeight, ← mul_div_assoc, le_div_iff₀ bandWidth_pos]
    nlinarith [Real.pi_gt_d2, Real.pi_pos, mul_le_mul_of_nonneg_left hb he0]
  have hsin : 6 / 5 * e ≤ Real.sin (axisAngle e) := by
    have h := Real.mul_le_sin hθ0 (by linarith [Real.pi_gt_three])
    refine le_trans ?_ h
    rw [div_mul_eq_mul_div 2 Real.pi, le_div_iff₀ Real.pi_pos]
    nlinarith [Real.pi_pos, Real.pi_lt_d2]
  calc 6 / 5 * e ≤ 1 * Real.sin (axisAngle e) := by linarith
    _ ≤ axisZ (a, e) := mul_le_mul_of_nonneg_right hq (le_trans (by linarith) hsin)

theorem axisZ_nonpos (he : e ≤ 0) (he' : -(9 / 64) ≤ e) : axisZ (a, e) ≤ 0 := by
  have h0 := axisAngle_nonneg (e := -e) (by linarith)
  have h1 : axisAngle (-e) ≤ Real.pi := by
    refine (le_abs_self _).trans ((abs_axisAngle_le _).trans ?_)
    rw [abs_neg, abs_of_nonpos he]
    nlinarith [Real.pi_pos]
  rw [← neg_neg e, axisZ_neg, neg_nonpos]
  exact mul_nonneg (axisFactor_pos a).le (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)

/-- **Near the centre, below or steeply above the axis, the pole of the page is avoided.** -/
theorem axis_offRay_of_small (h : a ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2) (hc : e ≤ 0 ∨ a ≤ e / 6) :
    axisY (a, e) + axisZ (a, e) ≤ 9 / 10 * (√2 * √(axisY (a, e) ^ 2 + axisZ (a, e) ^ 2)) := by
  have ha : |a| ≤ 9 / 64 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg e]) (by norm_num)
  obtain ⟨e1, e2⟩ := abs_le.1 (abs_le_of_sq_le_sq
    (show e ^ 2 ≤ (9 / 64) ^ 2 by nlinarith [sq_nonneg a]) (by norm_num))
  set Y := axisY (a, e)
  set Z := axisZ (a, e)
  set N := √(Y ^ 2 + Z ^ 2) with hN
  have hN2 : N ^ 2 = Y ^ 2 + Z ^ 2 := Real.sq_sqrt (by positivity)
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have h2 : 7 / 5 ≤ √2 := (Real.le_sqrt (by norm_num) zero_le_two).2 (by norm_num)
  have hY : Y ≤ N := (le_abs_self Y).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg Z]))
  have hZ : Z ≤ N := (le_abs_self Z).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg Y]))
  have hkey : N ≤ 9 / 10 * (√2 * N) := by nlinarith
  by_cases he : e ≤ 0
  · linarith [show Z ≤ 0 from axisZ_nonpos he e1]
  by_cases hY0 : Y ≤ 0
  · linarith
  have hYa : Y ≤ 11 / 10 * max a 0 := axisY_le_of_small ha e
  have ha0 : 0 ≤ a := by
    by_contra hn
    rw [max_eq_right (not_le.1 hn).le] at hYa
    linarith
  rw [max_eq_left ha0] at hYa
  have hc' := hc.resolve_left he
  have hZe : 6 / 5 * e ≤ Z := axisZ_ge_of_small ha0 (not_le.1 he).le e2
  have hYZ : 3 * Y ≤ Z := by linarith
  refine (pow_le_pow_iff_left₀ (by linarith) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two, hN2]
  nlinarith [mul_nonneg (not_le.1 hY0).le (sub_nonneg.2 hYZ), sq_nonneg Z]

/-- Near the centre steep directions have a latitude below `9/10`. -/
theorem latitude_lt_of_small (h : a ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2) (hc : a ≤ 3 / 5 * |e|)
    (hN : 0 < axisY (a, e) ^ 2 + axisZ (a, e) ^ 2) :
    axisY (a, e) / √(axisY (a, e) ^ 2 + axisZ (a, e) ^ 2) < 9 / 10 := by
  have ha : |a| ≤ 9 / 64 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg e]) (by norm_num)
  have he : |e| ≤ 9 / 64 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg a]) (by norm_num)
  rw [div_lt_iff₀ (Real.sqrt_pos.2 hN)]
  set Y := axisY (a, e)
  by_cases hY0 : Y ≤ 0
  · nlinarith [Real.sqrt_pos.2 hN]
  have hYa : Y ≤ 11 / 10 * max a 0 := axisY_le_of_small ha e
  have ha0 : 0 ≤ a := by
    by_contra hn
    rw [max_eq_right (not_le.1 hn).le] at hYa
    linarith
  rw [max_eq_left ha0] at hYa
  have hZe : 6 / 5 * |e| ≤ |axisZ (a, e)| := by
    rcases le_total 0 e with h1 | h1
    · rw [abs_of_nonneg h1] at he ⊢
      exact (axisZ_ge_of_small ha0 h1 he).trans (le_abs_self _)
    · rw [abs_of_nonpos h1] at he ⊢
      exact (axisZ_ge_of_small ha0 (by linarith) he).trans ((le_abs_self _).trans_eq (by
        rw [axisZ_neg, abs_neg]))
  refine (pow_lt_pow_iff_left₀ (not_le.1 hY0).le (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN.le, ← sq_abs (axisZ (a, e))]
  nlinarith [not_le.1 hY0]

end Small

end BordismPresentation.ModularFunctor

end
