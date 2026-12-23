/-
The slab coordinates of the two circles and of the straight ribbon in the middle of the picture.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.CouponZones

/-!
# The middle of the picture in the slab

In the middle the height is the logarithm of the distance and the turn the crossing turn.  A point
of the axis of either solid torus lies at `slabPlace` of its height and of its place on the two
circles, a point of the equator's radius keeps one place.  A move out of the page keeps the height
and the latitude to first order, so the sign of its first coordinate in the slab is elementary:
the framings point to the front.

## Main definitions

* `BordismPresentation.ModularFunctor.slabPlace`: the point of the slab over a place.

## Main results

* `BordismPresentation.ModularFunctor.slabCoord_axis_middle`, `slabCoord_swap_axis_middle`,
  `slabCoord_radius`, `slabCoord_swap_radius`.
* `BordismPresentation.ModularFunctor.hasDerivAt_slabCoord_axis`,
  `hasDerivAt_slabCoord_swap_axis`, `hasDerivAt_slabCoord_radius`,
  `hasDerivAt_slabCoord_swap_radius`.
-/

open Set Filter RibbonGraphB
open DGGPR (sqRadius)
open DGGPR.Spanning (sqRadius_smul)
open scoped ContDiff Topology Manifold Real

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The point of the slab at the height `h` over the stereographic coordinates `q`. -/
def slabPlace (h : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 + slabShrink q.1, 1 / 2 + slabShrink q.2, 5 / 8 * (h + 1 / 4))

section Middle

theorem exp_logRadius {w : ℝ × ℝ × ℝ} (hw : w ≠ 0) :
    Real.exp (logRadius w) = √(sqRadius w) := by
  rw [logRadius, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (sqRadius_pos hw)]
  ring_nf

/-- In the middle the height is the logarithm of the distance. -/
theorem pictureHeight_middle {w : ℝ × ℝ × ℝ} (h : logRadius w ∈ Icc (-(7 / 100)) 1) :
    pictureHeight w = logRadius w := by
  have := Real.log_two_gt_d9
  rw [pictureHeight_eq_heightBase ⟨by linarith [log_marks.2.1, h.1], by linarith [h.2]⟩,
    heightBase_of_mem h]

/-- In the middle the lift moves no point. -/
theorem pictureLift_middle {w : ℝ × ℝ × ℝ} (hw : w ≠ 0) (h : logRadius w ∈ Icc (-(7 / 100)) 1) :
    pictureLift w = w := by
  rw [pictureLift, pictureHeight_middle h, exp_logRadius hw,
    div_self (Real.sqrt_pos.2 (sqRadius_pos hw)).ne', one_smul]

theorem crossingSwitch_of_ge {y : ℝ} (h : -(1 / √2) + 1 / 25 ≤ y) : crossingSwitch y = 0 := by
  rw [crossingSwitch, smoothStep_of_ge (by linarith) h, sub_self]

theorem invSqrtTwo_mem : (707 / 1000 : ℝ) ≤ 1 / √2 ∧ 1 / √2 ≤ 708 / 1000 := by
  have e : (1 : ℝ) / √2 = √2 / 2 := by
    field_simp
    linarith [Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)]
  have h1 : (1414 : ℝ) / 1000 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √2 ≤ 1416 / 1000 := (Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩
  rw [e]
  constructor <;> linarith

theorem frontSwitch_of_le {a : ℝ} (h : a ≤ 9 / 10) : frontSwitch a = 0 :=
  smoothStep_of_le (by norm_num) h

theorem pictureAngle_first {h : ℝ} (hh : h ∈ Icc (-(7 / 100)) (7 / 10)) :
    pictureAngle h (-(Real.exp h / 2)) = π / 2 * crossingTurn h (-(Real.exp h / 2)) := by
  obtain ⟨u1, u2⟩ := invSqrtTwo_mem
  have he := Real.exp_pos h
  have hf := frontSwitch_of_le (a := -(Real.exp h / 2)) (by linarith)
  rcases le_or_gt (-(51 / 1000)) h with h1 | h1
  · rw [pictureAngle_of_mem ⟨h1, by linarith [hh.2]⟩, hf, zero_mul, sub_zero]
  · rw [pictureAngle, crossingTurn, hf, crossingSwitch_of_ge (by
      linarith [Real.exp_le_one_iff.2 (show h ≤ 0 by linarith)])]
    ring

theorem pictureAngle_second {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    pictureAngle h (-(1 / Real.exp h)) = π / 2 * crossingTurn h (-(1 / Real.exp h)) := by
  obtain ⟨u1, u2⟩ := invSqrtTwo_mem
  have he := Real.exp_pos h
  have hf := frontSwitch_of_le (a := -(1 / Real.exp h))
    (by linarith [show 0 < 1 / Real.exp h by positivity])
  rcases le_or_gt h (191 / 200) with h1 | h1
  · rw [pictureAngle_of_mem ⟨by linarith [hh.1], h1⟩, hf, zero_mul, sub_zero]
  · rw [pictureAngle, crossingTurn, hf, crossingSwitch_of_ge (by
      have : 1 / Real.exp h ≤ 60 / 100 := by
        rw [div_le_iff₀ he]
        linarith [Real.add_one_le_exp h]
      linarith)]
    ring

theorem pictureAngle_axis {h : ℝ} (hh : h ≤ 1) : pictureAngle h 1 = 0 := by
  obtain ⟨u1, u2⟩ := invSqrtTwo_mem
  rw [pictureAngle, crossingSwitch_of_ge (by linarith), frontSwitch,
    smoothStep_of_ge (a := (9 / 10 : ℝ)) (by norm_num) (by norm_num), topStep,
    smoothStep_of_le (a := (27 / 20 - (53 / 400) ^ 2 / 20 : ℝ)) (by norm_num)
      (hh.trans (by norm_num))]
  ring

end Middle

section Places

/-- A multiple of a direction, read in the slab. -/
theorem pictureSlab_direction {r : ℝ} (hr : 0 < r) {u : ℝ × ℝ × ℝ} (hu : sqRadius u = 1) :
    pictureSlab (r • u) =
      slabPlace (logRadius (r • u)) (frontSlope u.1 u.2.1 u.2.2, slabSlope u.2.1 u.2.2) := by
  have h2 : (√2 : ℝ) ≠ 0 := by positivity
  rw [pictureSlab, sqRadius_smul, hu, mul_one, Real.sqrt_sq hr.le, slabPlace, frontSlope,
    slabSlope_eq]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [show r - (r * u.2.1 + r * u.2.2) / √2 = r * (1 - (u.2.1 + u.2.2) / √2) by ring,
    show (r * u.2.2 - r * u.2.1) / √2 = r * ((-u.2.1 + u.2.2) / √2) by ring,
    mul_div_mul_left _ _ hr.ne', mul_div_mul_left _ _ hr.ne']
  congr 3
  rw [show √2 - u.2.1 - u.2.2 = √2 * (1 - (u.2.1 + u.2.2) / √2) by field_simp; ring,
    mul_div_mul_left _ _ h2]

/-- A point with a direction, read in the slab. -/
theorem slabCoord_of_direction {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {r θ : ℝ}
    (hr : 0 < r) {v : ℝ × ℝ × ℝ} (hv : sqRadius v = 1) (hw : pictureCoords x = r • v)
    (hL : logRadius (pictureCoords x) ∈ Icc (-(7 / 100)) 1)
    (hθ : pictureAngle (logRadius (pictureCoords x)) v.2.1 = θ) :
    slabCoord x = slabPlace (logRadius (pictureCoords x))
      (frontSlope (turnAboutSecond θ v).1 v.2.1 (turnAboutSecond θ v).2.2,
        slabSlope v.2.1 (turnAboutSecond θ v).2.2) := by
  have hne : pictureCoords x ≠ 0 :=
    hw ▸ smul_ne_zero hr.ne' (ne_zero_of_sqRadius_pos (hv ▸ one_pos))
  have hlat : pictureLatitude (r • v) = v.2.1 := by
    rw [pictureLatitude, sqRadius_smul, hv, mul_one, Real.sqrt_sq hr.le]
    simp [hr.ne']
  rw [slabCoord, pictureLift_middle hne hL, hw, pictureTurn, hlat, ← hw, hθ, hw,
    turnAboutSecond_smul, pictureSlab_direction hr (by rw [sqRadius_turnAboutSecond, hv])]
  rw [logRadius, logRadius, sqRadius_smul, sqRadius_smul, sqRadius_turnAboutSecond]
  rfl

/-- A point of the first circle. -/
theorem slabCoord_of_firstCircle {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {σ Y Z : ℝ}
    (hw : pictureCoords x = (0, Y, Z)) (hc : Y ^ 2 + Z ^ 2 = -(2 * Y)) (hY : Y < 0)
    (hσ : σ * |Z| = Z) (hL : logRadius (pictureCoords x) ∈ Icc (-(7 / 100)) (7 / 10)) :
    slabCoord x =
      slabPlace (logRadius (pictureCoords x)) (firstPlace σ (logRadius (pictureCoords x))) := by
  have hn : sqRadius (0, Y, Z) = -(2 * Y) := by
    simp only [sqRadius]
    linear_combination hc
  set r := √(-(2 * Y)) with hr'
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  have hr2 : r ^ 2 = -(2 * Y) := Real.sq_sqrt (by linarith)
  set L := logRadius (pictureCoords x) with hL'
  have hexp : Real.exp L = r := by
    rw [hL', hw, exp_logRadius (ne_zero_of_sqRadius_pos (by rw [hn]; linarith)), hn]
  have ha : r * firstDepth L = |Z| := by
    rw [firstDepth, hexp, ← Real.sqrt_sq_eq_abs, show Z ^ 2 = r ^ 2 * (1 - (r / 2) ^ 2) by
      linear_combination hc + (-1 + r ^ 2 / 4 - Y / 2) * hr2,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hv : ((0, Y, Z) : ℝ × ℝ × ℝ) = r • (0, -(r / 2), σ * firstDepth L) := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, true_and]
    exact ⟨by linear_combination hr2 / 2, by linear_combination -hσ - σ * ha⟩
  have h1 : sqRadius (0, -(r / 2), σ * firstDepth L) = 1 := by
    have := hn
    rw [hv, sqRadius_smul, ← hr2] at this
    exact (mul_eq_left₀ (pow_ne_zero 2 hr.ne')).1 this
  rw [slabCoord_of_direction hr h1 (hw.trans hv) ⟨hL.1, hL.2.trans (by norm_num)⟩
    (θ := π / 2 * crossingTurn L (-(r / 2)))
    (by show pictureAngle L (-(r / 2)) = _; rw [← hexp, pictureAngle_first hL])]
  simp [firstPlace, turnAboutSecond, hexp, ← hL']

/-- A point of the second circle. -/
theorem slabCoord_of_secondCircle {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {σ X : ℝ}
    (hw : pictureCoords x = (X, -1, 0)) (hσ : σ * |X| = X)
    (hL : logRadius (pictureCoords x) ∈ Icc (0 : ℝ) 1) :
    slabCoord x =
      slabPlace (logRadius (pictureCoords x)) (secondPlace σ (logRadius (pictureCoords x))) := by
  have hn : sqRadius (X, -1, 0) = X ^ 2 + 1 := by simp [sqRadius]
  set r := √(X ^ 2 + 1) with hr'
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r ^ 2 = X ^ 2 + 1 := Real.sq_sqrt (by positivity)
  set L := logRadius (pictureCoords x) with hL'
  have hexp : Real.exp L = r := by
    rw [hL', hw, exp_logRadius (ne_zero_of_sqRadius_pos (by rw [hn]; positivity)), hn]
  have ha : r * secondDepth L = |X| := by
    rw [secondDepth, hexp, ← Real.sqrt_sq_eq_abs, show X ^ 2 = r ^ 2 * (1 - (1 / r) ^ 2) by
      field_simp; linarith, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hv : ((X, -1, 0) : ℝ × ℝ × ℝ) = r • (σ * secondDepth L, -(1 / r), 0) := by
    simp only [Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq, and_true]
    exact ⟨by linear_combination -hσ - σ * ha, by field_simp⟩
  have h1 : sqRadius (σ * secondDepth L, -(1 / r), 0) = 1 := by
    have := hn
    rw [hv, sqRadius_smul, ← hr2] at this
    exact (mul_eq_left₀ (pow_ne_zero 2 hr.ne')).1 this
  rw [slabCoord_of_direction hr h1 (hw.trans hv) ⟨le_trans (by norm_num) hL.1, hL.2⟩
    (θ := π / 2 * crossingTurn L (-(1 / r)))
    (by show pictureAngle L (-(1 / r)) = _; rw [← hexp, pictureAngle_second hL])]
  simp [secondPlace, turnAboutSecond, hexp, ← hL']

/-- A point of the straight ribbon. -/
theorem slabCoord_of_ray {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {Y : ℝ}
    (hw : pictureCoords x = (0, Y, 0)) (hY : 0 < Y)
    (hL : logRadius (pictureCoords x) ∈ Icc (-(7 / 100)) 1) :
    slabCoord x = slabPlace (logRadius (pictureCoords x)) (0, slabSlope 1 0) := by
  have hv : ((0, Y, 0) : ℝ × ℝ × ℝ) = Y • (0, 1, 0) := by simp
  rw [slabCoord_of_direction hY (by simp [sqRadius]) (hw.trans hv) hL (θ := 0)
    (pictureAngle_axis hL.2)]
  simp [turnAboutSecond, frontSlope]

theorem axisY_zero_neg {e : ℝ} (he : Real.cos (axisAngle e) ≠ 1) :
    axisY (0, e) = Real.cos (axisAngle e) - 1 ∧ axisZ (0, e) = Real.sin (axisAngle e) ∧
      Real.cos (axisAngle e) - 1 < 0 :=
  ⟨by simp [axisY, axisFactor], by simp [axisZ, axisFactor],
    sub_neg.2 ((Real.cos_le_one _).lt_of_ne he)⟩

theorem axisY_radius_pos {R : ℝ} (hR : 0 < R) :
    axisY (R, 0) = axisFactor R - 1 ∧ axisZ (R, 0) = 0 ∧ 0 < axisFactor R - 1 := by
  have h := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + R ^ 2 by nlinarith)
  rw [Real.sqrt_one] at h
  exact ⟨by simp [axisY, axisAngle, bandHeight], by simp [axisZ, axisAngle, bandHeight],
    by rw [axisFactor]; linarith⟩

/-- **The axis of the first solid torus in the middle.** -/
theorem slabCoord_axis_middle {e σ : ℝ} (he : Real.cos (axisAngle e) ≠ 1)
    (hσ : σ * |Real.sin (axisAngle e)| = Real.sin (axisAngle e))
    (hL : logRadius (pictureCoords (solidPoint (0, 0, e))) ∈ Icc (-(7 / 100)) (7 / 10)) :
    slabCoord (solidPoint (0, 0, e)) = slabPlace (logRadius (pictureCoords (solidPoint (0, 0, e))))
      (firstPlace σ (logRadius (pictureCoords (solidPoint (0, 0, e))))) := by
  obtain ⟨hY, hZ, hneg⟩ := axisY_zero_neg he
  refine slabCoord_of_firstCircle (pictureCoords_axis 0 e) ?_ (hY ▸ hneg) (hZ ▸ hσ) hL
  rw [hY, hZ]
  linear_combination Real.sin_sq_add_cos_sq (axisAngle e)

theorem pictureCoords_swap_axis_zero {e : ℝ} (he : Real.cos (axisAngle e) ≠ 1) :
    pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (0, 0, e))) =
      (Real.sin (axisAngle e) / (1 - Real.cos (axisAngle e)), -1, 0) := by
  obtain ⟨hY, hZ, hneg⟩ := axisY_zero_neg he
  have hn : axisY (0, e) ^ 2 + axisZ (0, e) ^ 2 = 2 * (1 - Real.cos (axisAngle e)) := by
    rw [hY, hZ]
    linear_combination Real.sin_sq_add_cos_sq (axisAngle e)
  have h0 : 1 - Real.cos (axisAngle e) ≠ 0 := by linarith
  rw [pictureCoords_swap_axis (by rw [axisSquare, hn]; linarith), axisSquare, hn, hY, hZ]
  refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> field_simp <;> ring

/-- **The axis of the second solid torus in the middle.** -/
theorem slabCoord_swap_axis_middle {e σ : ℝ} (he : Real.cos (axisAngle e) ≠ 1)
    (hσ : σ * |Real.sin (axisAngle e)| = Real.sin (axisAngle e))
    (hL : logRadius (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (0, 0, e)))) ∈
      Icc (0 : ℝ) 1) :
    slabCoord (Manifold.sphereEquiv swapTori (solidPoint (0, 0, e))) =
      slabPlace (logRadius (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (0, 0, e)))))
        (secondPlace σ
          (logRadius (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (0, 0, e)))))) := by
  have h0 := (axisY_zero_neg he).2.2
  refine slabCoord_of_secondCircle (pictureCoords_swap_axis_zero he) ?_ hL
  rw [abs_div, abs_of_pos (show 0 < 1 - Real.cos (axisAngle e) by linarith), ← mul_div_assoc, hσ]

/-- **The radius of the equator of the first solid torus in the middle.** -/
theorem slabCoord_radius {R : ℝ} (hR : 0 < R)
    (hL : logRadius (pictureCoords (solidPoint (R, 0, 0))) ∈ Icc (-(7 / 100)) 1) :
    slabCoord (solidPoint (R, 0, 0)) =
      slabPlace (logRadius (pictureCoords (solidPoint (R, 0, 0)))) (0, slabSlope 1 0) := by
  obtain ⟨hY, hZ, hpos⟩ := axisY_radius_pos hR
  refine slabCoord_of_ray (Y := axisFactor R - 1) ?_ hpos hL
  rw [pictureCoords_axis, hY, hZ]

theorem pictureCoords_swap_radius {R : ℝ} (hR : 0 < R) :
    pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (R, 0, 0))) =
      (0, 2 / (axisFactor R - 1), 0) := by
  obtain ⟨hY, hZ, hpos⟩ := axisY_radius_pos hR
  rw [pictureCoords_swap_axis (by rw [axisSquare, hY, hZ]; positivity), axisSquare, hY, hZ]
  refine Prod.ext (by simp) (Prod.ext ?_ rfl)
  field_simp
  ring

/-- **The radius of the equator of the second solid torus in the middle.** -/
theorem slabCoord_swap_radius {R : ℝ} (hR : 0 < R)
    (hL : logRadius (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (R, 0, 0)))) ∈
      Icc (-(7 / 100)) 1) :
    slabCoord (Manifold.sphereEquiv swapTori (solidPoint (R, 0, 0))) =
      slabPlace (logRadius (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (R, 0, 0)))))
        (0, slabSlope 1 0) :=
  slabCoord_of_ray (pictureCoords_swap_radius hR)
    (div_pos two_pos (axisY_radius_pos hR).2.2) hL

end Places

section Frames

theorem contDiff_pictureAngle : ContDiff ℝ ∞ fun q : ℝ × ℝ => pictureAngle q.1 q.2 := by
  have h1 : ∀ a b : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothStep a b q.1 :=
    fun a b => (contDiff_smoothStep a b).comp contDiff_fst
  have h2 : ∀ a b : ℝ, ContDiff ℝ ∞ fun q : ℝ × ℝ => smoothStep a b q.2 :=
    fun a b => (contDiff_smoothStep a b).comp contDiff_snd
  exact contDiff_const.mul (((h1 _ _).add ((contDiff_const.sub (h2 _ _)).mul
    (((h1 _ _).sub (contDiff_const.mul (h1 _ _))).add (h1 _ _)))).sub
      (((h2 _ _).mul (h1 _ _)).mul (contDiff_const.sub (h1 _ _))))

theorem hasDerivAt_sqRadius {W : ℝ → ℝ × ℝ × ℝ} {w' : ℝ × ℝ × ℝ} {t : ℝ}
    (hW : HasDerivAt W w' t) (hY : w'.2.1 = 0)
    (horth : (W t).1 * w'.1 + (W t).2.2 * w'.2.2 = 0) :
    HasDerivAt (fun s => sqRadius (W s)) 0 t := by
  obtain ⟨h1, h2, h3⟩ := TangleB.hasDerivAt_coords hW
  refine (((h1.pow 2).add (h2.pow 2)).add (h3.pow 2)).congr_deriv ?_
  simp [hY]
  linear_combination 2 * horth

/-- The first coordinate in the slab of a move keeping the distance. -/
theorem hasDerivAt_pictureSlab_front {T : ℝ → ℝ × ℝ × ℝ} {T' : ℝ × ℝ × ℝ} {t : ℝ}
    (hT : HasDerivAt T T' t) (hY : T'.2.1 = 0) (horth : (T t).1 * T'.1 + (T t).2.2 * T'.2.2 = 0)
    (hden : 0 < √2 * √(sqRadius (T t)) - ((T t).2.1 + (T t).2.2)) :
    ∃ D, HasDerivAt (fun s => pictureSlab (T s)) D t ∧ D.2.2 = 0 ∧
      (T'.2.2 = 0 → D.2.1 = 0) ∧ ∃ k > (0 : ℝ), D.1 = k *
      (T'.1 * (√2 * √(sqRadius (T t)) - ((T t).2.1 + (T t).2.2)) + (T t).1 * T'.2.2) := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have hsq : sqRadius (T t) ≠ 0 := fun e => by
    have e' : T t = 0 := by
      by_contra h
      exact (sqRadius_pos h).ne' e
    simp [sqRadius, e'] at hden
  have hS := hasDerivAt_sqRadius hT hY horth
  have hρ : HasDerivAt (fun s => √(sqRadius (T s))) 0 t := by
    simpa using hS.sqrt hsq
  have hlog : HasDerivAt (fun s => logRadius (T s)) 0 t := by
    simpa [logRadius] using (hS.log hsq).div_const 2
  set ρ := √(sqRadius (T t))
  set E := ρ - ((T t).2.1 + (T t).2.2) / √2
  have hE : √2 * ρ - ((T t).2.1 + (T t).2.2) = √2 * E := by
    simp only [E]
    field_simp
  have hE0 : 0 < E := pos_of_mul_pos_right (hE ▸ hden) h2.le
  obtain ⟨hx, hy, hz⟩ := TangleB.hasDerivAt_coords hT
  have hD := hρ.fun_sub ((hy.fun_add hz).div_const √2)
  have hξ := hx.fun_div hD hE0.ne'
  have hη := ((hz.fun_sub hy).div_const √2).fun_div hD hE0.ne'
  obtain ⟨K, hK, hk⟩ := hasDerivAt_slabShrink ((T t).1 / E)
  obtain ⟨K', -, hk'⟩ := hasDerivAt_slabShrink (((T t).2.2 - (T t).2.1) / √2 / E)
  refine ⟨_, ((hk.comp t hξ).const_add (1 / 2 : ℝ)).prodMk
    (((hk'.comp t hη).const_add (1 / 2 : ℝ)).prodMk
      ((hlog.add_const (1 / 4 : ℝ)).const_mul (5 / 8 : ℝ))), by simp,
    fun h => by simp [hY, h],
    K / (√2 * E ^ 2), div_pos hK (by positivity), ?_⟩
  rw [hE]
  show K * ((T'.1 * E - (T t).1 * (0 - (T'.2.1 + T'.2.2) / √2)) / E ^ 2) = _
  rw [hY]
  field_simp
  ring

/-- **A move across the page**, keeping the distance and the latitude to first order, keeps the
height in the slab; its coordinate to the front has the sign of an elementary expression. -/
theorem hasDerivAt_slabCoord_across
    {γ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {w w' : ℝ × ℝ × ℝ}
    (hγ : HasDerivAt (fun s => pictureCoords (γ s)) w' 0) (hw : pictureCoords (γ 0) = w)
    (hn : 0 < sqRadius w) (hY : w'.2.1 = 0) (horth : w.1 * w'.1 + w.2.2 * w'.2.2 = 0)
    (hL : logRadius w ∈ Icc (-(7 / 100)) 1) {θ : ℝ}
    (hθ : pictureAngle (logRadius w) (pictureLatitude w) = θ)
    (hden : 0 < √2 * √(sqRadius w) - (w.2.1 + (turnAboutSecond θ w).2.2)) :
    ∃ D, HasDerivAt (fun s => slabCoord (γ s)) D 0 ∧ D.2.2 = 0 ∧
      ((turnAboutSecond θ w').2.2 = 0 → D.2.1 = 0) ∧ ∃ k > (0 : ℝ), D.1 = k *
      ((turnAboutSecond θ w').1 * (√2 * √(sqRadius w) - (w.2.1 + (turnAboutSecond θ w).2.2)) +
        (turnAboutSecond θ w).1 * (turnAboutSecond θ w').2.2) := by
  subst hw
  set W := fun s => pictureCoords (γ s) with hW
  have hne := ne_zero_of_sqRadius_pos hn
  have hS := hasDerivAt_sqRadius hγ hY horth
  have hρ : HasDerivAt (fun s => √(sqRadius (W s))) 0 0 := by simpa using hS.sqrt hn.ne'
  have hlog : HasDerivAt (fun s => logRadius (W s)) 0 0 := by
    simpa [logRadius] using (hS.log hn.ne').div_const 2
  have hH : HasDerivAt (fun s => pictureHeight (W s)) 0 0 := by
    have h := (contDiff_heightBase.differentiable (by simp) (logRadius (W 0))).hasDerivAt.comp
      0 hlog
    rw [mul_zero] at h
    refine h.congr_of_eventuallyEq ?_
    have := Real.log_two_gt_d9
    filter_upwards [hlog.continuousAt.eventually_mem (Icc_mem_nhds
      (show Real.log (1 / 2) < logRadius (W 0) by linarith [log_marks.2.1, hL.1])
      (show logRadius (W 0) < 2 * Real.log 2 by linarith [hL.2]))] with s hs
    exact pictureHeight_eq_heightBase hs
  have hρ0 : √(sqRadius (W 0)) ≠ 0 := (Real.sqrt_pos.2 hn).ne'
  have hV : HasDerivAt (fun s => pictureLift (W s)) w' 0 := by
    refine ((hH.exp.fun_div hρ hρ0).fun_smul hγ).congr_deriv ?_
    rw [pictureHeight_middle hL, exp_logRadius hne]
    simp [hρ0, W, div_self]
  obtain ⟨hV1, hV2, hV3⟩ := TangleB.hasDerivAt_coords hV
  have hV0 : pictureLift (W 0) = W 0 := pictureLift_middle hne hL
  have hSV := hasDerivAt_sqRadius hV hY (by rw [hV0]; exact horth)
  have hVne : sqRadius (pictureLift (W 0)) ≠ 0 := by rw [hV0]; exact hn.ne'
  have hlogV : HasDerivAt (fun s => logRadius (pictureLift (W s))) 0 0 := by
    simpa [logRadius] using (hSV.log hVne).div_const 2
  have hlat : HasDerivAt (fun s => pictureLatitude (pictureLift (W s))) 0 0 := by
    have h := hV2.fun_div (hSV.sqrt hVne) (by rw [hV0]; exact hρ0)
    simpa [pictureLatitude, hY] using h
  have hA : HasDerivAt (fun s => pictureAngle (logRadius (pictureLift (W s)))
      (pictureLatitude (pictureLift (W s)))) 0 0 := by
    refine (HasFDerivAt.comp_hasDerivAt (l := fun q : ℝ × ℝ => pictureAngle q.1 q.2) 0
      (contDiff_pictureAngle.differentiable (by simp) _).hasFDerivAt
      (hlogV.prodMk hlat)).congr_deriv ?_
    exact map_zero _
  have hA0 : pictureAngle (logRadius (pictureLift (W 0))) (pictureLatitude (pictureLift (W 0))) =
      θ := by rw [hV0]; exact hθ
  have hT : HasDerivAt (fun s => pictureTurn (pictureLift (W s))) (turnAboutSecond θ w') 0 := by
    refine (((hA.cos.fun_mul hV1).fun_sub (hA.sin.fun_mul hV3)).prodMk
      (hV2.prodMk ((hA.sin.fun_mul hV1).fun_add
        (hA.cos.fun_mul hV3)))).congr_deriv ?_
    simp [hA0, turnAboutSecond]
  have hT0 : pictureTurn (pictureLift (W 0)) = turnAboutSecond θ (W 0) := by
    rw [pictureTurn, hA0, hV0]
  have hρT : √(sqRadius (pictureTurn (pictureLift (W 0)))) = √(sqRadius (W 0)) := by
    rw [hT0, sqRadius_turnAboutSecond]
  obtain ⟨D, hD, hD3, hD2, k, hk, hD1⟩ := hasDerivAt_pictureSlab_front hT
    (by simp [turnAboutSecond, hY])
    (by
      rw [hT0]
      simp only [turnAboutSecond]
      linear_combination horth +
        ((W 0).1 * w'.1 + (W 0).2.2 * w'.2.2) * Real.cos_sq_add_sin_sq θ)
    (by rw [hρT, hT0]; exact hden)
  refine ⟨D, hD, hD3, hD2, k, hk, ?_⟩
  rw [hD1, hρT, hT0]
  rfl

/-- On the first circle a move to the back is read to the back. -/
theorem front_first_pos {r c s Z : ℝ} (hr : 0 < r) (hc : √2 / 2 ≤ c) (hcs : c ^ 2 + s ^ 2 = 1)
    (hZ : |Z| ≤ r) : 0 < c * (√2 * r - (-(r ^ 2 / 2) + c * Z)) - s ^ 2 * Z := by
  have h2 : 0 < √2 := by positivity
  have hq := Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have := mul_le_mul_of_nonneg_right hc (show 0 ≤ √2 * r + r ^ 2 / 2 by positivity)
  have := le_abs_self Z
  nlinarith [mul_pos h2 (pow_pos hr 2)]

/-- On the second circle a move towards the third axis is read to the back. -/
theorem front_second_pos {r c s X : ℝ} (hr : 0 < r) (hs : √2 / 2 ≤ s) (hcs : c ^ 2 + s ^ 2 = 1)
    (hX : |X| ≤ r) : 0 < s * (√2 * r - (-1 + s * X)) - c ^ 2 * X := by
  have h2 : 0 < √2 := by positivity
  have hq := Real.mul_self_sqrt (zero_le_two : (0 : ℝ) ≤ 2)
  have := mul_le_mul_of_nonneg_right hs (show 0 ≤ √2 * r + 1 by positivity)
  have := le_abs_self X
  nlinarith

theorem hasDerivAt_pictureCoords_solidPoint {a b e : ℝ → ℝ} {a' b' e' : ℝ}
    (ha : HasDerivAt a a' 0) (hb : HasDerivAt b b' 0) (he : HasDerivAt e e' 0) (hb0 : b 0 = 0)
    (ha' : a' = 0) :
    HasDerivAt (fun s => pictureCoords (solidPoint (a s, b s, e s)))
      (-(b' / (√(1 + a 0 ^ 2) - a 0)),
        -(Real.sin (axisAngle (e 0)) * (2 * π / bandWidth * (e' / √(1 + e 0 ^ 2)))) /
          (√(1 + a 0 ^ 2) - a 0),
        Real.cos (axisAngle (e 0)) * (2 * π / bandWidth * (e' / √(1 + e 0 ^ 2))) /
          (√(1 + a 0 ^ 2) - a 0)) 0 := by
  have hne : √(1 + a 0 ^ 2) - a 0 ≠ 0 := by
    rw [sqrt_sub_eq_inv_axisFactor]
    exact inv_ne_zero (axisFactor_pos _).ne'
  have hS : HasDerivAt (fun s => √(1 + a s ^ 2 + b s ^ 2) - a s) 0 0 := by
    refine (((((ha.pow 2).const_add 1).add (hb.pow 2)).sqrt (by simp; positivity)).sub
      ha).congr_deriv ?_
    simp [hb0, ha']
  have hθ := hasDerivAt_axisAngle he
  have hv : √(1 + a 0 ^ 2 + b 0 ^ 2) - a 0 = √(1 + a 0 ^ 2) - a 0 := by simp [hb0]
  have h := ((hb.fun_div hS (hv ▸ hne)).fun_neg).prodMk
    (((hθ.cos.fun_div hS (hv ▸ hne)).sub_const 1).prodMk (hθ.sin.fun_div hS (hv ▸ hne)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · rw [hv]
    simp only [hb0]
    generalize √(1 + a 0 ^ 2) - a 0 = S at hne ⊢
    ext <;> field_simp <;> ring
  · have hp : 0 < √(1 + a s ^ 2 + b s ^ 2) := Real.sqrt_pos.2 (by positivity)
    simp only [pictureCoords_eq, coe_solidPoint, PiLp.smul_apply, smul_eq_mul, solidDir, solidScale,
      Prod.mk.injEq]
    simp [axisAngle, solidAngle]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

theorem hasDerivAt_pictureCoords_swap {a b e : ℝ → ℝ} {a' b' e' : ℝ} (ha : HasDerivAt a a' 0)
    (hb : HasDerivAt b b' 0) (he : HasDerivAt e e' 0) (hb0 : b 0 = 0) (ha' : a' = 0)
    (h0 : a 0 = 0 ∧ e' = 0 ∨ e 0 = 0)
    (hne : √(1 + a 0 ^ 2) - Real.cos (axisAngle (e 0)) ≠ 0) :
    HasDerivAt (fun s => pictureCoords (Manifold.sphereEquiv swapTori
        (solidPoint (a s, b s, e s))))
      (Real.cos (axisAngle (e 0)) * (2 * π / bandWidth * (e' / √(1 + e 0 ^ 2))) /
          (√(1 + a 0 ^ 2) - Real.cos (axisAngle (e 0))), 0,
        b' / (√(1 + a 0 ^ 2) - Real.cos (axisAngle (e 0)))) 0 := by
  have hθ := hasDerivAt_axisAngle he
  have hS : HasDerivAt (fun s => √(1 + a s ^ 2 + b s ^ 2) - Real.cos (axisAngle (e s))) 0 0 := by
    refine (((((ha.pow 2).const_add 1).add (hb.pow 2)).sqrt (by simp; positivity)).sub
      hθ.cos).congr_deriv ?_
    rcases h0 with ⟨-, h⟩ | h <;> simp [hb0, ha', h, axisAngle, bandHeight]
  have hv : √(1 + a 0 ^ 2 + b 0 ^ 2) - Real.cos (axisAngle (e 0)) =
      √(1 + a 0 ^ 2) - Real.cos (axisAngle (e 0)) := by simp [hb0]
  have h := (hθ.sin.fun_div hS (hv ▸ hne)).prodMk
    (((ha.fun_div hS (hv ▸ hne)).sub_const 1).prodMk (hb.fun_div hS (hv ▸ hne)))
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · rw [hv]
    simp only [hb0, ha']
    generalize √(1 + a 0 ^ 2) - Real.cos (axisAngle (e 0)) = S at hne ⊢
    ext <;> field_simp <;> ring
  · have hp : 0 < √(1 + a s ^ 2 + b s ^ 2) := Real.sqrt_pos.2 (by positivity)
    simp only [pictureCoords_eq, Manifold.coe_sphereEquiv, swapTori_apply, coe_solidPoint,
      PiLp.smul_apply, smul_eq_mul, solidDir, solidScale, Prod.mk.injEq]
    simp [axisAngle, solidAngle]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- **The framing of the first circle**: across the page at a point of the axis. -/
theorem hasDerivAt_slabCoord_axis {e : ℝ} (he : Real.cos (axisAngle e) ≠ 1)
    (hL : logRadius (pictureCoords (solidPoint (0, 0, e))) ∈ Icc (-(7 / 100)) (7 / 10)) :
    ∃ D, HasDerivAt (fun s => slabCoord (solidPoint (0, s, e))) D 0 ∧ D.2.2 = 0 ∧ D.1 < 0 ∧
      (Real.sin (π / 2 * crossingTurn (logRadius (pictureCoords (solidPoint (0, 0, e))))
        (-(Real.exp (logRadius (pictureCoords (solidPoint (0, 0, e)))) / 2))) = 0 →
          D.2.1 = 0) := by
  obtain ⟨hY, hZ, hneg⟩ := axisY_zero_neg he
  have hd := hasDerivAt_pictureCoords_solidPoint (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) e) rfl rfl
  simp only [id_eq] at hd
  have hw := pictureCoords_axis 0 e
  rw [hY, hZ] at hw
  set c₀ := Real.cos (axisAngle e)
  set s₀ := Real.sin (axisAngle e)
  have hcs : s₀ ^ 2 + c₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have hn : sqRadius (0, c₀ - 1, s₀) = -(2 * (c₀ - 1)) := by
    simp only [sqRadius]
    linear_combination hcs
  rw [hw] at hL ⊢
  set L := logRadius (0, c₀ - 1, s₀)
  set r := √(sqRadius (0, c₀ - 1, s₀)) with hr'
  have hr2 : r ^ 2 = -(2 * (c₀ - 1)) := by rw [hr', Real.sq_sqrt (by rw [hn]; linarith), hn]
  have hr : 0 < r := Real.sqrt_pos.2 (by rw [hn]; linarith)
  have hexp : Real.exp L = r := exp_logRadius (ne_zero_of_sqRadius_pos (by rw [hn]; linarith))
  have hsr : |s₀| ≤ r := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (c₀ - 1)]) hr.le
  have hlat : pictureLatitude (0, c₀ - 1, s₀) = -(r / 2) := by
    rw [pictureLatitude, ← hr', div_eq_iff hr.ne']
    linear_combination hr2 / 2
  set θ := π / 2 * crossingTurn L (-(r / 2)) with hθ'
  obtain ⟨hc, -⟩ := cos_quarter_ge (crossingTurn_mem L (-(r / 2))).1
    (hexp ▸ crossingTurn_first_le L)
  have hden : 0 < √2 * r - (c₀ - 1 + Real.cos θ * s₀) := by
    have h1 : Real.cos θ * s₀ ≤ r := (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans hsr)
    nlinarith [Real.one_lt_sqrt_two]
  obtain ⟨D, hD, hD3, hD2, k, hk, hD1⟩ := hasDerivAt_slabCoord_across (θ := θ)
    (γ := fun s => solidPoint (0, s, e)) hd hw (Real.sqrt_pos.1 hr) (by simp) (by simp)
    ⟨hL.1, hL.2.trans (by norm_num)⟩
    (by rw [hlat, hθ', ← hexp]; exact pictureAngle_first hL)
    (by simpa [turnAboutSecond, ← hr'] using hden)
  refine ⟨D, hD, hD3, ?_, fun hz => hD2 ?_⟩
  swap
  · rw [hexp, ← hθ'] at hz
    simp [turnAboutSecond, hz]
  rw [hD1]
  refine mul_neg_of_pos_of_neg hk ?_
  have hp := front_first_pos (r := r) hr hc (Real.cos_sq_add_sin_sq θ) hsr
  have e1 : c₀ - 1 = -(r ^ 2 / 2) := by linear_combination hr2 / 2
  simp [turnAboutSecond, ← hr']
  rw [e1]
  linarith

/-- **The framing of the second circle**: across the page at a point of the exchanged axis. -/
theorem hasDerivAt_slabCoord_swap_axis {e : ℝ} (he : Real.cos (axisAngle e) ≠ 1)
    (hL : logRadius (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (0, 0, e)))) ∈
      Icc (0 : ℝ) 1) :
    ∃ D, HasDerivAt (fun s => slabCoord (Manifold.sphereEquiv swapTori (solidPoint (0, s, e)))) D
      0 ∧ D.2.2 = 0 ∧ D.1 < 0 ∧
      (Real.cos (π / 2 * crossingTurn
        (logRadius (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (0, 0, e)))))
        (-(1 / Real.exp (logRadius (pictureCoords
          (Manifold.sphereEquiv swapTori (solidPoint (0, 0, e)))))))) = 0 → D.2.1 = 0) := by
  have hw := pictureCoords_swap_axis_zero he
  have hneg := (axisY_zero_neg he).2.2
  have hd := hasDerivAt_pictureCoords_swap (hasDerivAt_const (0 : ℝ) (0 : ℝ))
    (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) e) rfl rfl (Or.inl ⟨rfl, rfl⟩)
    (by simp; linarith)
  simp only [id_eq] at hd
  set c₀ := Real.cos (axisAngle e)
  set X := Real.sin (axisAngle e) / (1 - c₀)
  have hm : 0 < (1 - c₀)⁻¹ := inv_pos.2 (by linarith)
  rw [hw] at hL ⊢
  set L := logRadius (X, -1, 0)
  set r := √(sqRadius (X, -1, 0)) with hr'
  have hn : 0 < sqRadius (X, -1, 0) := by simp [sqRadius]; positivity
  have hr : 0 < r := Real.sqrt_pos.2 hn
  have hexp : Real.exp L = r := exp_logRadius (ne_zero_of_sqRadius_pos hn)
  have hXr : |X| ≤ r := abs_le_of_sq_le_sq (by
    rw [hr', Real.sq_sqrt hn.le]; simp [sqRadius]) hr.le
  have hlat : pictureLatitude (X, -1, 0) = -(1 / r) := by
    rw [pictureLatitude, ← hr', neg_div]
  set θ := π / 2 * crossingTurn L (-(1 / r)) with hθ'
  obtain ⟨hs, -⟩ := sin_quarter_ge (by
    have := half_le_crossingTurn_second L
    rwa [hexp, inv_eq_one_div] at this) (crossingTurn_mem L (-(1 / r))).2
  have hden : 0 < √2 * r - (-1 + Real.sin θ * X) := by
    have h1 : Real.sin θ * X ≤ r := (le_abs_self _).trans (by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)).trans hXr)
    nlinarith [Real.one_lt_sqrt_two]
  obtain ⟨D, hD, hD3, hD2, k, hk, hD1⟩ := hasDerivAt_slabCoord_across (θ := θ)
    (γ := fun s => Manifold.sphereEquiv swapTori (solidPoint (0, s, e))) hd hw hn rfl
    (by simp) ⟨le_trans (by norm_num) hL.1, hL.2⟩
    (by rw [hlat, hθ', ← hexp]; exact pictureAngle_second hL)
    (by simpa [turnAboutSecond, ← hr'] using hden)
  refine ⟨D, hD, hD3, ?_, fun hz => hD2 ?_⟩
  swap
  · rw [hexp, ← hθ'] at hz
    simp [turnAboutSecond, hz]
  rw [hD1]
  refine mul_neg_of_pos_of_neg hk ?_
  have hp := mul_pos hm (front_second_pos (r := r) hr hs (Real.cos_sq_add_sin_sq θ) hXr)
  simp [turnAboutSecond, ← hr']
  linear_combination hp

/-- **The framing of the straight ribbon**: a move `(v, u)` in the second and third coordinate at
a point of the equator's radius is read to the front with the sign of `-v`. -/
theorem hasDerivAt_slabCoord_radius {R : ℝ} (hR : 0 < R) (v u : ℝ)
    (hL : logRadius (pictureCoords (solidPoint (R, 0, 0))) ∈ Icc (-(7 / 100)) 1) :
    ∃ D, HasDerivAt (fun s => slabCoord (solidPoint (R, s * v, s * u))) D 0 ∧ D.2.2 = 0 ∧
      (u = 0 → D.2.1 = 0) ∧ ∃ k > (0 : ℝ), D.1 = -(k * v) := by
  obtain ⟨hY, hZ, hpos⟩ := axisY_radius_pos hR
  have hne : 0 < √(1 + R ^ 2) - R := by
    rw [sqrt_sub_eq_inv_axisFactor]
    exact inv_pos.2 (axisFactor_pos R)
  have hd := hasDerivAt_pictureCoords_solidPoint (hasDerivAt_const (0 : ℝ) R)
    ((hasDerivAt_id (0 : ℝ)).mul_const v) ((hasDerivAt_id (0 : ℝ)).mul_const u) (by simp) rfl
  simp only [id_eq] at hd
  have hw := pictureCoords_axis R 0
  rw [hY, hZ] at hw
  rw [hw] at hL
  have hn : √(sqRadius (0, axisFactor R - 1, 0)) = axisFactor R - 1 := by
    simp [sqRadius, Real.sqrt_sq hpos.le]
  have hden : 0 < √2 * (axisFactor R - 1) - (axisFactor R - 1) := by
    nlinarith [Real.one_lt_sqrt_two]
  obtain ⟨D, hD, hD3, hD2, k, hk, hD1⟩ := hasDerivAt_slabCoord_across (θ := 0)
    (γ := fun s => solidPoint (R, s * v, s * u)) hd
    (w := (0, axisFactor R - 1, 0)) (by simpa using hw) (by simp [sqRadius]; positivity)
    (by simp [axisAngle, bandHeight]) (by simp [axisAngle, bandHeight]) hL
    (by rw [pictureLatitude, hn]; simpa [hpos.ne'] using pictureAngle_axis hL.2)
    (by rw [hn]; simpa [turnAboutSecond] using hden)
  refine ⟨D, hD, hD3, fun hz => hD2 (by simp [turnAboutSecond, hz]),
    k * ((√(1 + R ^ 2) - R)⁻¹ * (√2 * (axisFactor R - 1) - (axisFactor R - 1))),
    mul_pos hk (mul_pos (inv_pos.2 hne) hden), ?_⟩
  rw [hD1, hn]
  simp [turnAboutSecond]
  ring

/-- **The framing of the straight ribbon in the second ball**: the same move at a point of the
exchanged radius is read to the front with the sign of `u`. -/
theorem hasDerivAt_slabCoord_swap_radius {R : ℝ} (hR : 0 < R) (v u : ℝ)
    (hL : logRadius (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (R, 0, 0)))) ∈
      Icc (-(7 / 100)) 1) :
    ∃ D, HasDerivAt (fun s => slabCoord (Manifold.sphereEquiv swapTori
      (solidPoint (R, s * v, s * u)))) D 0 ∧ D.2.2 = 0 ∧ (v = 0 → D.2.1 = 0) ∧
      ∃ k > (0 : ℝ), D.1 = k * u := by
  obtain ⟨hY, hZ, hpos⟩ := axisY_radius_pos hR
  have hS : 1 < √(1 + R ^ 2) := by
    rw [Real.lt_sqrt zero_le_one]
    nlinarith
  have hd := hasDerivAt_pictureCoords_swap (hasDerivAt_const (0 : ℝ) R)
    ((hasDerivAt_id (0 : ℝ)).mul_const v) ((hasDerivAt_id (0 : ℝ)).mul_const u) (by simp) rfl
    (Or.inr (by simp)) (by simp [axisAngle, bandHeight]; linarith)
  simp only [id_eq] at hd
  have hw := pictureCoords_swap_radius hR
  rw [hw] at hL
  set Y := 2 / (axisFactor R - 1)
  have hY' : 0 < Y := div_pos two_pos hpos
  have hn : √(sqRadius (0, Y, 0)) = Y := by simp [sqRadius, Real.sqrt_sq hY'.le]
  have hden : 0 < √2 * Y - Y := by nlinarith [Real.one_lt_sqrt_two]
  obtain ⟨D, hD, hD3, hD2, k, hk, hD1⟩ := hasDerivAt_slabCoord_across (θ := 0)
    (γ := fun s => Manifold.sphereEquiv swapTori (solidPoint (R, s * v, s * u))) hd
    (w := (0, Y, 0)) (by simpa using hw) (by simp [sqRadius]; positivity) rfl
    (by simp) hL
    (by rw [pictureLatitude, hn]; simpa [hY'.ne'] using pictureAngle_axis hL.2)
    (by rw [hn]; simpa [turnAboutSecond] using hden)
  refine ⟨D, hD, hD3, fun hz => hD2 (by simp [turnAboutSecond, hz]),
    k * ((2 * π / bandWidth) / (√(1 + R ^ 2) - 1) * (√2 * Y - Y)),
    mul_pos hk (mul_pos (div_pos (div_pos (by positivity) bandWidth_pos) (by linarith)) hden), ?_⟩
  rw [hD1, hn]
  simp [turnAboutSecond, axisAngle, bandHeight]
  ring

end Frames

end BordismPresentation.ModularFunctor

end
