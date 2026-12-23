/-
The points of the plane of the axes on the way from the centres to the cuts.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.PageOrder

/-!
# The points of the axes up to the cuts

A point of an axis at a squared distance of at most `5 / 3` is at less than a quarter turn, so it
avoids the pole of the page and its place in the slab is in a fixed window.

## Main results

* `BordismPresentation.ModularFunctor.sphereLog_plane`, `sphereLog_swap_plane`.
* `BordismPresentation.ModularFunctor.pictureHeight_le_of_logRadius_le`,
  `one_le_pictureHeight_of_logRadius_ge`.
* `BordismPresentation.ModularFunctor.axis_side_bounds`, `axis_side_window`,
  `equator_window`.
* `BordismPresentation.ModularFunctor.spaceGauge_axis`, `exists_hasDerivAt_sq`.
* `BordismPresentation.ModularFunctor.cone_facts`, `axisSquare_near_face`.
-/

open scoped Manifold Real Topology
open Set Filter RibbonGraphB
open Metric (sphere)
open DGGPR (sqRadius)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The square of the distance on the axis. -/
theorem axisSquare_zero_fst (e : ℝ) :
    axisSquare (0, e) = 2 - 2 * Real.cos (axisAngle e) := by
  rw [axisSquare, axisY_zero_fst, axisZ_zero_fst]
  linear_combination Real.sin_sq_add_cos_sq (axisAngle e)

/-- The logarithm of the distance in the plane of the axes. -/
theorem sphereLog_plane (a e : ℝ) :
    sphereLog (solidPoint (a, 0, e)) = Real.log (axisSquare (a, e)) / 2 := by
  rw [sphereLog, pictureCoords_axis, logRadius, sqRadius_page]
  rfl

/-- The logarithm of the distance in the exchanged plane. -/
theorem sphereLog_swap_plane {a e : ℝ} (h : 0 < axisSquare (a, e)) :
    sphereLog (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e))) =
      Real.log 2 - Real.log (axisSquare (a, e)) / 2 := by
  rw [sphereLog, pictureCoords_swap_axis h, (logRadius_flip_axis h).2, Real.log_sqrt h.le]

/-- Below the middle the height is below it. -/
theorem pictureHeight_le_of_logRadius_le {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (h : logRadius v ≤ -(7 / 100)) : pictureHeight v ≤ -(7 / 100) := by
  have hb : heightBase (logRadius v) ≤ -(7 / 100) :=
    (monotone_heightBase h).trans_eq (heightBase_of_mem ⟨le_rfl, by norm_num⟩)
  rw [pictureHeight_of_le (by linarith [Real.log_two_gt_d9])]
  by_cases hh : logRadius v ≤ Real.log (1 / 2)
  · have hq : sqRadius v ≤ 1 / 4 := by
      have := (logRadius_le_iff hv (by norm_num)).1 hh
      norm_num at this ⊢
      exact this
    have hg := spaceGauge_le hq
    have hw0 : 0 ≤ gaugeWeight (logRadius v) := sub_nonneg.2 (smoothStep_le_one _ _ _)
    have hw1 : gaugeWeight (logRadius v) ≤ 1 := sub_le_self _ (smoothStep_nonneg _ _ _)
    nlinarith
  · rwa [gaugeWeight_of_ge (not_le.1 hh).le, zero_mul, add_zero]

/-- Above the middle the height is above it. -/
theorem one_le_pictureHeight_of_logRadius_ge {v : ℝ × ℝ × ℝ} (hv : v ≠ 0)
    (h : 1 ≤ logRadius v) : 1 ≤ pictureHeight v := by
  by_cases h' : logRadius v ≤ 2 * Real.log 2
  · rw [pictureHeight_eq_heightBase ⟨by linarith [log_marks.2.1, Real.log_two_gt_d9], h'⟩]
    exact (heightBase_of_mem ⟨by norm_num, le_rfl⟩).symm.le.trans (monotone_heightBase h)
  · rw [not_le] at h'
    rw [pictureHeight_flipSpace hv (by linarith [Real.log_two_gt_d9])]
    have := (pictureHeight_mem_of_lt (flipSpace_ne_zero hv) (by
      rw [logRadius_flipSpace hv]; linarith [Real.log_two_gt_d9])).2
    linarith

section Side

variable {σ R : ℝ}

/-- **Within the squared distance `5 / 3` on an axis.** -/
theorem axis_side_bounds (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (hR' : R ≤ √3)
    (hS : axisSquare (0, σ * R) ≤ 5 / 3) :
    0 < axisSquare (0, σ * R) ∧ |axisAngle (σ * R)| < π / 2 ∧
      |bandHeight (σ * R)| < 1 / 4 ∧
      -(13 / 20) ≤ axisY (0, σ * R) / √(axisSquare (0, σ * R)) ∧
      axisY (0, σ * R) + axisZ (0, σ * R) ≤
        9 / 10 * (√2 * √(axisY (0, σ * R) ^ 2 + axisZ (0, σ * R) ^ 2)) := by
  have hS0 := axisSquare_side hσ hR hR'
  have hY : axisY (0, σ * R) = -(axisSquare (0, σ * R) / 2) := by
    rw [axisSquare_zero_fst, axisY_zero_fst]
    ring
  set S := axisSquare (0, σ * R) with hSd
  have hN := Real.sqrt_pos.2 hS0
  have hN2 := Real.sq_sqrt hS0.le
  have habs : |axisAngle (σ * R)| ≤ π := by
    have h1 : |axisAngle (σ * R)| = axisAngle R := by
      have := (axisAngle_zero ▸ strictMono_axisAngle hR : 0 < axisAngle R).le
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_nonneg this]
      · rw [neg_one_mul, axisAngle_neg, abs_neg, abs_of_nonneg this]
    rw [h1]
    exact axisAngle_sqrt_three ▸ strictMono_axisAngle.monotone hR'
  have hθ : |axisAngle (σ * R)| < π / 2 := by
    by_contra hc
    rw [not_lt] at hc
    have := Real.cos_nonpos_of_pi_div_two_le_of_le hc (by linarith [Real.pi_pos])
    rw [Real.cos_abs] at this
    linarith [axisSquare_zero_fst (σ * R)]
  refine ⟨hS0, hθ, ?_, ?_, ?_⟩
  · rw [axisAngle, abs_mul, abs_of_pos Real.two_pi_pos] at hθ
    nlinarith [Real.pi_pos]
  · rw [le_div_iff₀ hN, hY]
    nlinarith
  · have hZ : axisZ (0, σ * R) ≤ √S := by
      rw [hSd, axisSquare]
      exact (le_abs_self _).trans (Real.abs_le_sqrt (by nlinarith [sq_nonneg (axisY (0, σ * R))]))
    rw [← axisSquare, ← hSd, hY]
    have h2 : 7 / 5 ≤ √2 := (Real.le_sqrt (by norm_num) zero_le_two).2 (by norm_num)
    nlinarith

/-- On the gauge the axis reads the square of the radius. -/
theorem spaceGauge_axis {a e : ℝ} (h : |bandHeight e| < 1 / 4) :
    spaceGauge (pictureCoords (solidPoint (a, 0, e))) = a ^ 2 + e ^ 2 := by
  rw [spaceGauge_pictureCoords_solidPoint h]
  simp [sqRadius]

end Side

/-- The places of the slopes in the slab. -/
theorem slabShrink_windows (r : ℝ) :
    (r < -1 → 1 / 2 + slabShrink r < 1 / 4) ∧
      (r ∈ Ioo (-1 : ℝ) 0 → 1 / 2 + slabShrink r ∈ Ioo (1 / 4 : ℝ) (1 / 2)) ∧
      (1 < r → 3 / 4 < 1 / 2 + slabShrink r) := by
  have h0 : slabShrink 0 = 0 := by simp [slabShrink]
  have hm : slabShrink (-1) = -(1 / 4) := by rw [slabShrink_neg, slabShrink_one]
  refine ⟨fun h => ?_, fun h => ⟨?_, ?_⟩, fun h => ?_⟩
  · linarith [strictMono_slabShrink h]
  · linarith [strictMono_slabShrink h.1]
  · linarith [strictMono_slabShrink h.2]
  · linarith [strictMono_slabShrink h, slabShrink_one]

/-- On the axis below the place is in the second eighth, above it in the last quarter. -/
theorem axis_side_window {R : ℝ} (hR : 0 < R) :
    (|axisAngle (-R)| < π / 2 →
      1 / 2 + slabShrink (pageSlope (axisY (0, -R)) (axisZ (0, -R))) ∈ Ioo (1 / 4 : ℝ) (1 / 2)) ∧
      (|axisAngle R| < π / 2 →
        3 / 4 < 1 / 2 + slabShrink (pageSlope (axisY (0, R)) (axisZ (0, R)))) :=
  ⟨fun h => (slabShrink_windows _).2.1
      (pageSlope_axis_below (neg_neg_of_pos hR) (abs_lt.1 h).1),
    fun h => (slabShrink_windows _).2.2 (pageSlope_axis_above hR (abs_lt.1 h).2)⟩

/-- On the radius of the equator the place is in the first quarter. -/
theorem equator_window {R : ℝ} (hR : 0 < R) :
    1 / 2 + slabShrink (pageSlope (axisY (R, 0)) (axisZ (R, 0))) < 1 / 4 ∧
      axisY (R, 0) + axisZ (R, 0) ≤
        9 / 10 * (√2 * √(axisY (R, 0) ^ 2 + axisZ (R, 0) ^ 2)) ∧
      axisY (R, 0) / √(axisSquare (R, 0)) = 1 := by
  obtain ⟨hY, hZ, hpos⟩ := axisY_radius_pos hR
  refine ⟨(slabShrink_windows _).1 (pageSlope_radius hR), ?_, ?_⟩
  · rw [hY, hZ, show ((axisFactor R - 1) ^ 2 + (0 : ℝ) ^ 2) = (axisFactor R - 1) ^ 2 by ring,
      Real.sqrt_sq hpos.le]
    have h2 : 7 / 5 ≤ √2 := (Real.le_sqrt (by norm_num) zero_le_two).2 (by norm_num)
    nlinarith
  · rw [axisSquare, hY, hZ, show ((axisFactor R - 1) ^ 2 + (0 : ℝ) ^ 2) =
      (axisFactor R - 1) ^ 2 by ring, Real.sqrt_sq hpos.le, div_self hpos.ne']

/-- A point of the cone of a positive length is off the centre in both readings. -/
theorem cone_facts {a e r : ℝ} (hr : 0 < r) (h1 : a ^ 2 + e ^ 2 = (r / 8) ^ 2)
    (h2 : a ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2) :
    ((a, 0, e) : ℝ × ℝ × ℝ) ≠ 0 ∧ a ^ 2 + (0 : ℝ) ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2 ∧
      0 < axisSquare (a, e) ∧ Real.log (axisSquare (a, e)) / 2 ≤ Real.log (9 / 25) := by
  have h0 : ((a, 0, e) : ℝ × ℝ × ℝ) ≠ 0 := fun h0 => by
    simp [Prod.ext_iff] at h0
    rw [h0.1, h0.2] at h1
    nlinarith
  have hq : a ^ 2 + (0 : ℝ) ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2 := by linarith
  obtain ⟨-, -, hne, hl⟩ := solidPoint_zone h0 hq
  refine ⟨h0, hq, ?_, ?_⟩
  · rw [pictureCoords_axis] at hne
    have := sqRadius_pos hne
    rwa [sqRadius_page] at this
  · rw [← sphereLog_plane]
    exact hl

/-- The squared distances on the two radii at the height `5 / 6` of the shell. -/
theorem axisSquare_near_face :
    19 / 10 ≤ axisSquare (equatorRadius (5 / 6), 0) ∧
      ∀ σ : ℝ, σ = 1 ∨ σ = -1 → 19 / 10 ≤ axisSquare (0, σ * axisRadius (5 / 6)) := by
  refine ⟨?_, fun σ hσ => ?_⟩
  · rw [show equatorRadius (5 / 6) = Real.exp (-(1 / 384)) by
      rw [equatorRadius, shellRadius_of_side (by simp [faceDist, axisDist]) (by simp [axisDist]),
        smoothStep_of_ge (by norm_num) (by norm_num)]
      norm_num [axisDist, sideProfile]]
    set R := Real.exp (-(1 / 384 : ℝ))
    have h1 : 99 / 100 ≤ R := le_trans (by norm_num) (Real.add_one_le_exp _)
    obtain ⟨hY, hZ, -⟩ := axisY_radius_pos (show 0 < R by linarith)
    have h2 : 7 / 5 ≤ √(1 + R ^ 2) :=
      (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
    rw [axisSquare, hY, hZ, axisFactor]
    nlinarith
  · have hR : axisAngle (axisRadius (5 / 6)) = π * (1 - 1 / 384) := by
      rw [axisRadius_eq_of_ge (by norm_num), faceProfile, mul_div_cancel₀ _ (by positivity),
        axisAngle, bandHeight, Real.arsinh_sinh]
      field_simp [bandWidth_pos.ne']
      ring
    have hc : Real.cos (axisAngle (σ * axisRadius (5 / 6))) =
        Real.cos (axisAngle (axisRadius (5 / 6))) := by
      rcases hσ with e | e <;> simp [e, axisAngle_neg]
    rw [axisSquare_zero_fst, hc, hR]
    have := Real.cos_nonpos_of_pi_div_two_le_of_le
      (show π / 2 ≤ π * (1 - 1 / 384) by nlinarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith

/-- The square follows a function without zero. -/
theorem exists_hasDerivAt_sq {f : ℝ → ℝ} {d t : ℝ} (hf : HasDerivAt f d t) (h : 0 < f t * d) :
    ∃ b > 0, HasDerivAt (fun s => f s ^ 2) b t :=
  ⟨2 * (f t * d), by positivity, (hf.fun_pow 2).congr_deriv (by ring)⟩

end BordismPresentation.ModularFunctor

end
