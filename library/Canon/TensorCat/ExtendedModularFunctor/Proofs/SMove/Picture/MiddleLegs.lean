/-
The five ribbons of the picture of the S-move in the middle of the slab.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegZones
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleCurves

/-!
# The ribbons in the middle

From the height `17/16` on the legs run along the axes of their solid tori or along the radius of
the equator.  The logarithm of the distance grows along each of the six; where it lies in the
middle they are at `slabPlace` of it and of the five places, the chart undoes the coordinates, and
each framing is, up to a multiple of the velocity, level and pointed to the front.

## Main results

* `BordismPresentation.ModularFunctor.slabCoord_hopfLeg_middle`, `slabCoord_hopfColeg_middle`,
  `slabCoord_hopfLeg_zero_middle`, `slabCoord_hopfColeg_zero_middle`.
* `BordismPresentation.ModularFunctor.exists_hasDerivAt_logRadius_hopfLeg` and its three variants.
* `BordismPresentation.ModularFunctor.exists_frame_hopfLeg_middle` and its three variants.
-/

open Set Filter RibbonGraphB
open DGGPR (sqRadius)
open scoped ContDiff Topology Manifold Real
open Metric (sphere)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The side of the axis to which the hole `1` or `2` leads. -/
def axisSide (k : ℕ) : ℝ :=
  if k = 1 then -1 else 1

/-- The logarithm of the distance of a point of the sphere from the centre of the first ball. -/
def sphereLog (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℝ :=
  logRadius (pictureCoords x)

theorem axisSide_cases (k : ℕ) : axisSide k = 1 ∨ axisSide k = -1 := by
  rw [axisSide]
  split_ifs <;> simp

section Points

theorem hopfSpace_side {Θ : ℝ → ℂ → ℂ} (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {k : ℕ}
    (hk : k = 1 ∨ k = 2) {r : ℝ} (hr : 17 / 16 ≤ r) :
    hopfSpace Θ (1 / 2, holePlace k, r) = (0, 0, axisSide k * axisRadius (r - 1)) := by
  obtain ⟨h1, h2⟩ := hopfSpace_axis hΘ hr
  rcases hk with rfl | rfl
  · rw [h1]; simp [axisSide]
  · rw [h2]; simp [axisSide]

theorem hopfLeg_axis {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ} (ht : 17 / 16 ≤ t) :
    hopfLeg k t = solidPoint (0, 0, axisSide k * axisRadius (t - 1)) := by
  rw [hopfLeg, legPath_of_ge k (by linarith), hopfChart,
    hopfSpace_side isSupportedFamily_holeMotion hk ht]

theorem hopfColeg_axis {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ} (ht : t ≤ -(1 / 16)) :
    hopfColeg k t =
      Manifold.sphereEquiv swapTori (solidPoint (0, 0, axisSide k * axisRadius (-t))) := by
  rw [hopfColeg, colegPath_of_le k (by linarith)]
  change Manifold.sphereEquiv swapTori
    (solidPoint (hopfSpace turnedMotion (1 / 2, holePlace k, 1 - t))) = _
  rw [hopfSpace_side isSupportedFamily_turnedMotion hk (by linarith),
    show 1 - t - 1 = -t by ring]

theorem turnedMotion_one_centre : turnedMotion 1 (holeCoord 0) = 0 := by
  rw [turnedMotion_centre, smoothStep_of_ge (by norm_num) (by norm_num), holeMotion_one_centre]

theorem hopfLeg_equator {t : ℝ} (ht : 17 / 16 ≤ t) :
    hopfLeg 0 t = solidPoint (equatorRadius (t - 1), 0, 0) := by
  rw [hopfLeg, legPath_of_ge 0 (by linarith), hopfChart,
    hopfSpace_equator holeMotion_one_centre ht]

theorem hopfColeg_equator {t : ℝ} (ht : t ≤ -(1 / 16)) :
    hopfColeg 0 t = Manifold.sphereEquiv swapTori (solidPoint (equatorRadius (-t), 0, 0)) := by
  rw [hopfColeg, colegPath_of_le 0 (by linarith)]
  change Manifold.sphereEquiv swapTori
    (solidPoint (hopfSpace turnedMotion (1 / 2, holePlace 0, 1 - t))) = _
  rw [hopfSpace_equator turnedMotion_one_centre (show (17 : ℝ) / 16 ≤ 1 - t by linarith),
    show 1 - t - 1 = -t by ring]

theorem equatorRadius_pos {τ : ℝ} (hτ : 0 ≤ τ) : 0 < equatorRadius τ :=
  shellRadius_pos (by simp [unitDirs]) hτ

theorem axisRadius_one : axisRadius 1 = √3 := by
  have h : Real.arsinh √3 = bandWidth / 2 := by
    have h := bandHeight_sqrt_three
    rw [bandHeight, div_eq_iff bandWidth_pos.ne'] at h
    rw [h]
    ring
  rw [axisRadius_eq_of_ge (by norm_num), faceProfile, sub_self, zero_div, sub_zero, mul_one, ← h,
    Real.sinh_arsinh, mul_div_cancel₀ _ (by positivity)]

theorem differentiableAt_axisRadius {τ : ℝ} (hτ : 0 ≤ τ) : DifferentiableAt ℝ axisRadius τ :=
  differentiableAt_of_deriv_ne_zero (deriv_axisRadius_pos hτ).ne'

theorem axisRadius_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    0 < axisRadius τ ∧ axisRadius τ ≤ √3 ∧ (τ < 1 → axisRadius τ < √3) := by
  have hm : StrictMonoOn axisRadius (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (fun s hs => (differentiableAt_axisRadius hs.1).continuousAt.continuousWithinAt)
      fun s hs => deriv_axisRadius_pos (interior_subset hs).1
  rw [← axisRadius_one]
  exact ⟨shellRadius_pos (by simp [unitDirs]) hτ.1,
    hm.monotoneOn hτ (right_mem_Icc.2 zero_le_one) hτ.2,
    fun h => hm hτ (right_mem_Icc.2 zero_le_one) h⟩

theorem strictMono_axisAngle : StrictMono axisAngle := fun _ _ h =>
  mul_lt_mul_of_pos_left (strictMono_bandHeight h) Real.two_pi_pos

/-- The angle of a point of either half of the axis. -/
theorem axisAngle_side {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (hR' : R ≤ √3) :
    Real.cos (axisAngle (σ * R)) ≠ 1 ∧ Real.sin (axisAngle (σ * R)) = σ * Real.sin (axisAngle R) ∧
      σ * |Real.sin (axisAngle (σ * R))| = Real.sin (axisAngle (σ * R)) ∧
      (R < √3 → 0 < Real.sin (axisAngle R)) := by
  have h0 : axisAngle 0 = 0 := by simp [axisAngle, bandHeight]
  have hneg : axisAngle (-R) = -axisAngle R := by simp [axisAngle, bandHeight_neg]
  have hp : 0 < axisAngle R := h0 ▸ strictMono_axisAngle hR
  have hle : axisAngle R ≤ π := axisAngle_sqrt_three ▸ strictMono_axisAngle.monotone hR'
  have hs : 0 ≤ Real.sin (axisAngle R) := Real.sin_nonneg_of_nonneg_of_le_pi hp.le hle
  have hc : Real.cos (axisAngle R) < 1 :=
    Real.cos_zero ▸ Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hle hp
  have hp' : R < √3 → 0 < Real.sin (axisAngle R) := fun h =>
    Real.sin_pos_of_pos_of_lt_pi hp (axisAngle_sqrt_three ▸ strictMono_axisAngle h)
  rcases hσ with rfl | rfl
  · simp only [one_mul, abs_of_nonneg hs]
    exact ⟨hc.ne, trivial, trivial, hp'⟩
  · simp only [neg_one_mul, hneg, Real.cos_neg, Real.sin_neg, abs_neg, abs_of_nonneg hs]
    exact ⟨hc.ne, trivial, trivial, hp'⟩

theorem axisSquare_side {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (hR' : R ≤ √3) :
    0 < axisSquare (0, σ * R) := by
  have h := (axisAngle_side hσ hR hR').1
  obtain ⟨hY, -, hneg⟩ := axisY_zero_neg h
  rw [axisSquare, hY]
  nlinarith [sq_nonneg (axisZ (0, σ * R))]

theorem axisSquare_equator {R : ℝ} (hR : 0 < R) : 0 < axisSquare (R, 0) := by
  obtain ⟨hY, hZ, hpos⟩ := axisY_radius_pos hR
  rw [axisSquare, hY, hZ]
  positivity

end Points

section Places

/-- The place of the hole `k` of the first ball among the five. -/
theorem slabCoord_hopfLeg_middle {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Icc (17 / 16 : ℝ) 2) (hL : sphereLog (hopfLeg k t) ∈ Icc (-(7 / 100)) (7 / 10)) :
    slabCoord (hopfLeg k t) = slabPlace (sphereLog (hopfLeg k t))
      (middlePlace (if k = 1 then 1 else 4) (sphereLog (hopfLeg k t))) := by
  obtain ⟨hR, hR', -⟩ := axisRadius_mem (τ := t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨hc, -, hσ, -⟩ := axisAngle_side (axisSide_cases k) hR hR'
  rw [hopfLeg_axis hk ht.1] at hL ⊢
  refine (slabCoord_axis_middle hc hσ hL).trans ?_
  rcases hk with rfl | rfl <;> simp [axisSide, sphereLog, middlePlace]

/-- The place of the hole `k` of the second ball among the five. -/
theorem slabCoord_hopfColeg_middle {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Icc (-1 : ℝ) (-(1 / 16))) (hL : sphereLog (hopfColeg k t) ∈ Icc (0 : ℝ) 1) :
    slabCoord (hopfColeg k t) = slabPlace (sphereLog (hopfColeg k t))
      (middlePlace (if k = 1 then 2 else 3) (sphereLog (hopfColeg k t))) := by
  obtain ⟨hR, hR', -⟩ := axisRadius_mem (τ := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨hc, -, hσ, -⟩ := axisAngle_side (axisSide_cases k) hR hR'
  rw [hopfColeg_axis hk ht.2] at hL ⊢
  refine (slabCoord_swap_axis_middle hc hσ hL).trans ?_
  rcases hk with rfl | rfl <;> simp [axisSide, sphereLog, middlePlace]

/-- The straight ribbon from the first ball. -/
theorem slabCoord_hopfLeg_zero_middle {t : ℝ} (ht : 17 / 16 ≤ t)
    (hL : sphereLog (hopfLeg 0 t) ∈ Icc (-(7 / 100)) 1) :
    slabCoord (hopfLeg 0 t) =
      slabPlace (sphereLog (hopfLeg 0 t)) (middlePlace 0 (sphereLog (hopfLeg 0 t))) := by
  rw [hopfLeg_equator ht] at hL ⊢
  exact slabCoord_radius (equatorRadius_pos (by linarith)) hL

/-- The straight ribbon to the second ball. -/
theorem slabCoord_hopfColeg_zero_middle {t : ℝ} (ht : t ≤ -(1 / 16))
    (hL : sphereLog (hopfColeg 0 t) ∈ Icc (-(7 / 100)) 1) :
    slabCoord (hopfColeg 0 t) =
      slabPlace (sphereLog (hopfColeg 0 t)) (middlePlace 0 (sphereLog (hopfColeg 0 t))) := by
  rw [hopfColeg_equator ht] at hL ⊢
  exact slabCoord_swap_radius (equatorRadius_pos (by linarith)) hL

end Places

section Growth

/-- Along a curve on the first axes the logarithm grows with `axisGrowth`. -/
theorem exists_hasDerivAt_sphereLog_axis {a e : ℝ → ℝ} {a' e' t : ℝ} (ha : HasDerivAt a a' t)
    (he : HasDerivAt e e' t) (h : 0 < axisSquare (a t, e t))
    (hg : 0 < axisGrowth (a t, e t) (a', e')) :
    ∃ l > 0, HasDerivAt (fun s => sphereLog (solidPoint (a s, 0, e s))) l t := by
  obtain ⟨k, hk, hd⟩ := hasDerivAt_log_axis ha he h
  refine ⟨_, mul_pos hk hg, hd.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)⟩
  show logRadius _ = _
  rw [pictureCoords_axis, (logRadius_axisPlane _ _).1]

/-- Along a curve on the exchanged axes it grows against `axisGrowth`. -/
theorem exists_hasDerivAt_sphereLog_swap {a e : ℝ → ℝ} {a' e' t : ℝ} (ha : HasDerivAt a a' t)
    (he : HasDerivAt e e' t) (h : 0 < axisSquare (a t, e t))
    (hg : axisGrowth (a t, e t) (a', e') < 0) :
    ∃ l > 0, HasDerivAt
      (fun s => sphereLog (Manifold.sphereEquiv swapTori (solidPoint (a s, 0, e s)))) l t := by
  obtain ⟨k, hk, hd⟩ := hasDerivAt_log_axis ha he h
  refine ⟨-(k * axisGrowth (a t, e t) (a', e')), neg_pos.2 (mul_neg_of_pos_of_neg hk hg),
    (hd.const_sub (Real.log 2)).congr_of_eventuallyEq ?_⟩
  have hc : ContinuousAt (fun s => axisSquare (a s, e s)) t := by
    have h1 := (hasDerivAt_axisFactor ha).continuousAt
    have h2 := (hasDerivAt_axisAngle he).continuousAt
    simp only [axisSquare, axisY, axisZ]
    fun_prop
  filter_upwards [hc.eventually_mem (Ioi_mem_nhds h)] with s hs
  show logRadius _ = _
  rw [pictureCoords_swap_axis hs, (logRadius_flip_axis hs).2, axisSquare]

theorem axisGrowth_side {σ R R' : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (hR' : R < √3) :
    ∃ c > 0, axisGrowth (0, σ * R) (0, σ * R') = c * R' := by
  obtain ⟨-, hs, -, hp⟩ := axisAngle_side hσ hR hR'.le
  refine ⟨Real.sin (axisAngle R) * (2 * π / bandWidth / √(1 + R ^ 2)),
    mul_pos (hp hR') (div_pos (div_pos Real.two_pi_pos bandWidth_pos)
      (Real.sqrt_pos.2 (by positivity))), ?_⟩
  rw [axisGrowth, hs]
  have h2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h3 : (σ * R) ^ 2 = R ^ 2 := by rw [mul_pow, sq σ, h2, one_mul]
  simp only [h3, zero_div, mul_zero, zero_add]
  linear_combination (Real.sin (axisAngle R) * (2 * π / bandWidth * (R' / √(1 + R ^ 2)))) * h2

theorem axisGrowth_equator {R R' : ℝ} (hR : 0 < R) :
    ∃ c > 0, axisGrowth (R, 0) (R', 0) = c * R' := by
  obtain ⟨-, -, hpos⟩ := axisY_radius_pos hR
  refine ⟨(axisFactor R - 1) / √(1 + R ^ 2),
    div_pos hpos (Real.sqrt_pos.2 (by positivity)), ?_⟩
  simp [axisGrowth, axisAngle, bandHeight]
  ring

theorem hasDerivAt_axisRadius_shift {t : ℝ} (ht : 1 ≤ t) :
    HasDerivAt (fun s => axisRadius (s - 1)) (deriv axisRadius (t - 1)) t :=
  ((differentiableAt_axisRadius (by linarith)).hasDerivAt).comp_sub_const t 1

theorem hasDerivAt_axisRadius_neg {t : ℝ} (ht : t ≤ 0) :
    HasDerivAt (fun s => axisRadius (-s)) (-deriv axisRadius (-t)) t := by
  refine (HasDerivAt.comp (h₂ := axisRadius) t
    (differentiableAt_axisRadius (by linarith)).hasDerivAt (hasDerivAt_neg t)).congr_deriv ?_
  ring

theorem exists_hasDerivAt_equatorRadius {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ c > 0, HasDerivAt equatorRadius c τ :=
  ⟨_, deriv_equatorRadius_pos hτ,
    (differentiableAt_of_deriv_ne_zero (deriv_equatorRadius_pos hτ).ne').hasDerivAt⟩

/-- The logarithm grows along the legs of the first ball to the holes `1`, `2`. -/
theorem exists_hasDerivAt_logRadius_hopfLeg {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Ioo (17 / 16 : ℝ) 2) :
    ∃ l > 0, HasDerivAt (fun s => sphereLog (hopfLeg k s)) l t := by
  obtain ⟨hR, hR', hlt⟩ := axisRadius_mem (τ := t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hd := deriv_axisRadius_pos (τ := t - 1) (by linarith [ht.1])
  obtain ⟨c, hc, hg⟩ := axisGrowth_side (R' := deriv axisRadius (t - 1)) (axisSide_cases k) hR
    (hlt (by linarith [ht.2]))
  obtain ⟨l, hl, h⟩ := exists_hasDerivAt_sphereLog_axis (hasDerivAt_const t (0 : ℝ))
    ((hasDerivAt_axisRadius_shift (by linarith [ht.1])).const_mul (axisSide k))
    (axisSquare_side (axisSide_cases k) hR hR') (by rw [hg]; exact mul_pos hc hd)
  exact ⟨l, hl, h.congr_of_eventuallyEq ((lt_mem_nhds ht.1).mono fun s hs => by
    simp only [hopfLeg_axis hk hs.le])⟩

/-- The logarithm grows along the legs of the second ball to the holes `1`, `2`. -/
theorem exists_hasDerivAt_logRadius_hopfColeg {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) (-(1 / 16))) :
    ∃ l > 0, HasDerivAt (fun s => sphereLog (hopfColeg k s)) l t := by
  obtain ⟨hR, hR', hlt⟩ := axisRadius_mem (τ := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd := deriv_axisRadius_pos (τ := -t) (by linarith [ht.2])
  obtain ⟨c, hc, hg⟩ := axisGrowth_side (R' := -deriv axisRadius (-t)) (axisSide_cases k) hR
    (hlt (by linarith [ht.1]))
  obtain ⟨l, hl, h⟩ := exists_hasDerivAt_sphereLog_swap (hasDerivAt_const t (0 : ℝ))
    ((hasDerivAt_axisRadius_neg (by linarith [ht.2])).const_mul (axisSide k))
    (axisSquare_side (axisSide_cases k) hR hR') (by rw [hg]; nlinarith)
  exact ⟨l, hl, h.congr_of_eventuallyEq ((gt_mem_nhds ht.2).mono fun s hs => by
    simp only [hopfColeg_axis hk hs.le])⟩

/-- The logarithm grows along the straight ribbon from the first ball. -/
theorem exists_hasDerivAt_logRadius_hopfLeg_zero {t : ℝ} (ht : t ∈ Ioc (17 / 16 : ℝ) 2) :
    ∃ l > 0, HasDerivAt (fun s => sphereLog (hopfLeg 0 s)) l t := by
  have hR := equatorRadius_pos (τ := t - 1) (by linarith [ht.1])
  obtain ⟨d, hd, hE⟩ := exists_hasDerivAt_equatorRadius (τ := t - 1)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨c, hc, hg⟩ := axisGrowth_equator (R' := d) hR
  obtain ⟨l, hl, h⟩ := exists_hasDerivAt_sphereLog_axis (hE.comp_sub_const t 1)
    (hasDerivAt_const t (0 : ℝ)) (axisSquare_equator hR) (by rw [hg]; exact mul_pos hc hd)
  exact ⟨l, hl, h.congr_of_eventuallyEq ((lt_mem_nhds ht.1).mono fun s hs => by
    simp only [hopfLeg_equator hs.le])⟩

/-- The logarithm grows along the straight ribbon to the second ball. -/
theorem exists_hasDerivAt_logRadius_hopfColeg_zero {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) (-(1 / 16))) :
    ∃ l > 0, HasDerivAt (fun s => sphereLog (hopfColeg 0 s)) l t := by
  have hR := equatorRadius_pos (τ := -t) (by linarith [ht.2])
  obtain ⟨d, hd, hE⟩ := exists_hasDerivAt_equatorRadius (τ := -t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hE' : HasDerivAt (fun s => equatorRadius (-s)) (-d) t :=
    (HasDerivAt.comp (h₂ := equatorRadius) t hE (hasDerivAt_neg t)).congr_deriv (by ring)
  obtain ⟨c, hc, hg⟩ := axisGrowth_equator (R' := -d) hR
  obtain ⟨l, hl, h⟩ := exists_hasDerivAt_sphereLog_swap hE'
    (hasDerivAt_const t (0 : ℝ)) (axisSquare_equator hR) (by rw [hg]; nlinarith)
  exact ⟨l, hl, h.congr_of_eventuallyEq ((gt_mem_nhds ht.2).mono fun s hs => by
    simp only [hopfColeg_equator hs.le])⟩

end Growth

section Regular

variable {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

theorem slabCoord_height (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (slabCoord x).2.2 = 5 / 8 * (pictureHeight (pictureCoords x) + 1 / 4) := by
  have e : logRadius (pictureTurn (pictureLift (pictureCoords x))) =
      pictureHeight (pictureCoords x) := by
    by_cases hx : pictureCoords x = 0
    · have h0 : logRadius (0 : ℝ × ℝ × ℝ) = 0 := by simp [logRadius, sqRadius]
      rw [hx, pictureHeight_middle (by rw [h0]; exact ⟨by norm_num, zero_le_one⟩), h0]
      simp [pictureLift, pictureTurn, turnAboutSecond, logRadius, sqRadius]
    · rw [← logRadius_pictureTurnBack, pictureTurnBack_pictureTurn, logRadius_pictureLift hx]
  rw [← e]
  rfl

/-- In the middle the chart undoes the coordinates off the pole of the projection. -/
theorem regular_middle (h0 : x.1 0 ≠ 1) {w : ℝ × ℝ × ℝ} (hw : pictureCoords x = w) (hne : w ≠ 0)
    (hL : logRadius w ∈ Icc (-(7 / 100)) 1)
    (hden : w.2.1 + (turnAboutSecond (pictureAngle (logRadius w) (pictureLatitude w)) w).2.2 <
      √2 * √(sqRadius w)) :
    pictureChart (slabCoord x) = x ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord x := by
  have hN : ((pictureTurn (pictureLift (pictureCoords x))).2.1 +
      (pictureTurn (pictureLift (pictureCoords x))).2.2) / √2 ≠
        √(sqRadius (pictureTurn (pictureLift (pictureCoords x)))) := by
    rw [hw, pictureLift_middle hne hL, pictureTurn, sqRadius_turnAboutSecond]
    refine ne_of_lt ?_
    rw [div_lt_iff₀ (Real.sqrt_pos.2 two_pos), mul_comm]
    exact hden
  exact ⟨pictureChart_slabCoord h0 (hw ▸ hne) hN, contMDiffAt_slabCoord h0 (hw ▸ hne) hN⟩

theorem turned_lt_of_nonpos {w : ℝ × ℝ × ℝ} (hne : w ≠ 0) (hY : w.2.1 ≤ 0) (θ : ℝ) :
    w.2.1 + (turnAboutSecond θ w).2.2 < √2 * √(sqRadius w) := by
  have h : (turnAboutSecond θ w).2.2 ≤ √(sqRadius (turnAboutSecond θ w)) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    simp only [sqRadius]
    nlinarith [sq_nonneg (turnAboutSecond θ w).1, sq_nonneg (turnAboutSecond θ w).2.1]
  rw [sqRadius_turnAboutSecond] at h
  nlinarith [Real.sqrt_pos.2 (sqRadius_pos hne), Real.one_lt_sqrt_two]

theorem regular_ray (h0 : x.1 0 ≠ 1) {Y : ℝ} (hw : pictureCoords x = (0, Y, 0)) (hY : 0 < Y)
    (hL : logRadius (pictureCoords x) ∈ Icc (-(7 / 100)) 1) :
    pictureChart (slabCoord x) = x ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord x := by
  rw [hw] at hL
  have hn : √(sqRadius (0, Y, 0)) = Y := by simp [sqRadius, Real.sqrt_sq hY.le]
  refine regular_middle h0 hw (fun e => hY.ne' (congrArg (fun v => v.2.1) e)) hL ?_
  rw [pictureLatitude, hn]
  simp only [ne_eq, hY.ne', not_false_eq_true, div_self]
  rw [pictureAngle_axis hL.2, turnAboutSecond_zero]
  simp only [add_zero]
  nlinarith [Real.one_lt_sqrt_two]

/-- On the first axis in the middle. -/
theorem regular_axis {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (hR' : R ≤ √3)
    (hL : sphereLog (solidPoint (0, 0, σ * R)) ∈ Icc (-(7 / 100)) 1) :
    pictureChart (slabCoord (solidPoint (0, 0, σ * R))) = solidPoint (0, 0, σ * R) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord (solidPoint (0, 0, σ * R)) := by
  have hw := pictureCoords_axis 0 (σ * R)
  have hne := (axisPlane_ne_zero (axisSquare_side hσ hR hR')).1
  obtain ⟨hY, -, hneg⟩ := axisY_zero_neg (axisAngle_side hσ hR hR').1
  rw [sphereLog, hw] at hL
  exact regular_middle (solidPoint_axis_fst_ne_one _ _) hw hne hL
    (turned_lt_of_nonpos hne (by show axisY (0, σ * R) ≤ 0; linarith) _)

/-- On the second axis in the middle. -/
theorem regular_swap_axis {σ R : ℝ} (hσ : σ = 1 ∨ σ = -1) (hR : 0 < R) (hR' : R ≤ √3)
    (hL : sphereLog (Manifold.sphereEquiv swapTori (solidPoint (0, 0, σ * R))) ∈
      Icc (-(7 / 100)) 1) :
    pictureChart (slabCoord (Manifold.sphereEquiv swapTori (solidPoint (0, 0, σ * R)))) =
        Manifold.sphereEquiv swapTori (solidPoint (0, 0, σ * R)) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord
        (Manifold.sphereEquiv swapTori (solidPoint (0, 0, σ * R))) := by
  have hw := pictureCoords_swap_axis_zero (axisAngle_side hσ hR hR').1
  have hne : ((Real.sin (axisAngle (σ * R)) / (1 - Real.cos (axisAngle (σ * R))), -1, 0) :
      ℝ × ℝ × ℝ) ≠ 0 := by simp [Prod.ext_iff]
  rw [sphereLog, hw] at hL
  exact regular_middle (swap_axis_fst_ne_one (axisSquare_side hσ hR hR')) hw hne hL
    (turned_lt_of_nonpos hne (by norm_num) _)

end Regular

section Frames

/-- Over a ribbon of the middle a framing is a given vector plus a multiple of the velocity. -/
theorem exists_velocity_split {G : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hG : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ G) {p q : ℝ → ℝ × ℝ × ℝ} {e v₀ D : ℝ × ℝ × ℝ}
    {s μ z t l : ℝ} (hs : s ≠ 0) (hp : HasDerivAt p (s • e) t) (hq₀ : q (1 / 2) = p t)
    (hq : HasDerivAt q (μ • v₀ + z • e) (1 / 2))
    (hsm : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord (G (p t)))
    (hL : sphereLog (G (p t)) ∈ Icc (-(7 / 100)) 1)
    (hl : 0 < l) (hlog : HasDerivAt (fun r => sphereLog (G (p r))) l t)
    (hD : HasDerivAt (fun r : ℝ => slabCoord (G (p t + r • v₀))) D 0) :
    ∃ (V : ℝ × ℝ × ℝ) (c : ℝ), HasDerivAt (fun r => slabCoord (G (p r))) V t ∧ 0 < V.2.2 ∧
      HasDerivAt (fun a => slabCoord (G (q a))) (μ • D + c • V) (1 / 2) := by
  set F := fun v => slabCoord (G v)
  have hF : HasFDerivAt F (fderiv ℝ F (p t)) (p t) :=
    ((contMDiffAt_iff_contDiffAt.1 (hsm.comp (p t) hG.contMDiffAt)).differentiableAt
      (by simp)).hasFDerivAt
  set A := fderiv ℝ F (p t)
  have hA : A v₀ = D := by
    have hline : HasDerivAt (fun r : ℝ => p t + r • v₀) v₀ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add (p t)
    exact HasDerivAt.unique (f := fun r : ℝ => F (p t + r • v₀))
      (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (l := F) hF hline (by simp)) hD
  have hV : HasDerivAt (fun r => slabCoord (G (p r))) (A (s • e)) t := hF.comp_hasDerivAt t hp
  refine ⟨A (s • e), z / s, hV, ?_, ?_⟩
  · obtain ⟨b, hb, hH⟩ := exists_hasDerivAt_pictureHeight
      (c := fun r => pictureCoords (G (p r))) hl hlog
      (fun h => by
        have := hL.1
        simp only [sphereLog] at this
        linarith [log_marks.2.1, Real.log_two_gt_d9])
      (fun h => by
        have := hL.2
        simp only [sphereLog] at this
        linarith [log_marks.2.1, Real.log_two_gt_d9])
    have h3 := (TangleB.hasDerivAt_coords hV).2.2
    have h4 : HasDerivAt (fun r => (slabCoord (G (p r))).2.2) (5 / 8 * b) t :=
      ((hH.add_const (1 / 4)).const_mul (5 / 8 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => slabCoord_height _)
    rw [h3.unique h4]
    positivity
  · refine (hF.comp_hasDerivAt_of_eq (1 / 2 : ℝ) hq hq₀.symm).congr_deriv ?_
    rw [map_add, map_smul, map_smul, map_smul, hA, smul_smul, div_mul_cancel₀ _ hs]

/-- On the axis the framing leaves the page and has no part along the first axis. -/
theorem hasDerivAt_hopfSpace_axis_page {Θ : ℝ → ℂ → ℂ}
    (hΘ : Manifold.IsSupportedFamily holeSquare Θ) {k : ℕ} (hk : k = 1 ∨ k = 2) {r : ℝ}
    (hr : 17 / 16 ≤ r) : ∃ c > (0 : ℝ), ∃ z : ℝ,
    HasDerivAt (fun a => hopfSpace Θ (a, holePlace k, r)) (0, -c, z) (1 / 2) := by
  set x := 2 * (k : ℝ) + smoothStep (1 / 32) (1 / 16) (r - 1) *
    (if k = 1 then bandZero - 2 else bandPole - 4)
  obtain ⟨c, hc, hD⟩ := hasDerivAt_holeDir_vertical x
  have hh : HasDerivAt (fun a : ℝ => (1 / 2 - a) / 2) (-1 / 2 : ℝ) (1 / 2) :=
    ((hasDerivAt_id (1 / 2 : ℝ)).const_sub (1 / 2)).div_const 2
  have hd : HasDerivAt (fun a => slabDir Θ (a, holePlace k, r))
      ((-1 / 2 : ℝ) • (0, c, 0)) (1 / 2) := by
    refine (HasDerivAt.scomp_of_eq (1 / 2 : ℝ) hD hh (by norm_num)).congr_of_eventuallyEq ?_
    filter_upwards [Metric.closedBall_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)]
      with a ha
    rw [Metric.mem_closedBall, Real.dist_eq, abs_sub_comm] at ha
    rw [slabDir_hole hΘ hk a r ha]
    rfl
  obtain ⟨h1, h2⟩ := slabDir_axis hΘ hr
  have hdir : (slabDir Θ (1 / 2, holePlace k, r)).1 = 0 ∧
      (slabDir Θ (1 / 2, holePlace k, r)).2.1 = 0 ∧
      (slabDir Θ (1 / 2, holePlace k, r)).2.2 ≠ 0 := by
    rcases hk with rfl | rfl
    · rw [h1]; simp
    · rw [h2]; simp
  have hu := slabDir_mem (Θ := Θ) (1 / 2, holePlace k, r)
  have hR := shellRadius_pos hu (show 0 ≤ r - 1 by linarith)
  have hcone : slabDir Θ (1 / 2, holePlace k, r) ∈ axisCones := by
    refine Or.inl ?_
    rw [show axisDist (slabDir Θ (1 / 2, holePlace k, r)) = 0 by
      rw [axisDist, hdir.1, hdir.2.1]; simp, mul_zero]
    exact div_pos (abs_pos.2 hdir.2.2) (by positivity)
  obtain ⟨-, L, α, β, hα, -, hL, hL'⟩ := contDiffAt_pressMap_axes
    (p := shellRadius (r - 1) (slabDir Θ (1 / 2, holePlace k, r)) •
      slabDir Θ (1 / 2, holePlace k, r))
    (Or.inl ⟨by rw [Prod.smul_fst, hdir.1, smul_zero],
      by rw [Prod.smul_snd, Prod.smul_fst, hdir.2.1, smul_zero],
      by simp only [Prod.smul_snd, smul_eq_mul]; exact mul_ne_zero hR.ne' hdir.2.2⟩)
  have hS : DifferentiableAt ℝ (fun a => shellRadius (r - 1) (slabDir Θ (a, holePlace k, r)))
      (1 / 2) :=
    DifferentiableAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ => shellRadius q.1 q.2)
      (f := fun a => (r - 1, slabDir Θ (a, holePlace k, r))) (1 / 2)
      ((contDiffAt_shellRadius (p := (r - 1, slabDir Θ (1 / 2, holePlace k, r))) hcone
        ).differentiableAt (by simp))
      ((differentiableAt_const (r - 1)).prodMk hd.differentiableAt)
  have hv := (hasDerivAt_diag_smul (R := fun a => shellRadius (r - 1) (slabDir Θ
    (a, holePlace k, r))) hL hL' hS.hasDerivAt hd).congr_of_eventuallyEq
      (Eventually.of_forall fun a => hopfSpace_eq_shell (p := (a, holePlace k, r))
        (show 1 < r by linarith))
  refine ⟨α * (shellRadius (r - 1) (slabDir Θ (1 / 2, holePlace k, r)) * (c / 2)),
    mul_pos hα (mul_pos hR (by linarith)),
    β * (deriv (fun a => shellRadius (r - 1) (slabDir Θ (a, holePlace k, r))) (1 / 2) *
      (slabDir Θ (1 / 2, holePlace k, r)).2.2), hv.congr_deriv ?_⟩
  rw [hdir.1, hdir.2.1]
  simp
  ring

theorem swap_contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞
    fun p => Manifold.sphereEquiv swapTori (solidPoint p) :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  ((Manifold.contMDiff_sphereEquiv swapTori).of_le le_top).comp contMDiff_solidPoint

/-- **The framing over the legs of the first ball to the holes `1`, `2`.** -/
theorem exists_frame_hopfLeg_middle {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Ioo (17 / 16 : ℝ) 2) (hL : sphereLog (hopfLeg k t) ∈ Icc (-(7 / 100)) (7 / 10)) :
    ∃ (V N : ℝ × ℝ × ℝ) (c : ℝ), HasDerivAt (fun s => slabCoord (hopfLeg k s)) V t ∧ 0 < V.2.2 ∧
      0 < N.1 ∧
      N.2.2 = 0 ∧
      (sphereLog (hopfLeg k t) ≤ crossingHeight - 1 / 10 ∨
        crossingHeight + 1 / 10 ≤ sphereLog (hopfLeg k t) → N.2.1 = 0) ∧
      HasDerivAt (fun a => slabCoord (hopfChart holeMotion (a, holePlace k, t)))
        (N + c • V) (1 / 2) := by
  obtain ⟨hR, hR', -⟩ := axisRadius_mem (τ := t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨l, hl, hlog⟩ := exists_hasDerivAt_logRadius_hopfLeg hk ht
  have hσ := axisSide_cases k
  set σ := axisSide k with hσ'
  have hev : (fun s => hopfLeg k s) =ᶠ[𝓝 t]
      fun s => solidPoint (0, 0, σ * axisRadius (s - 1)) :=
    (lt_mem_nhds ht.1).mono fun s hs => hopfLeg_axis hk hs.le
  rw [hopfLeg_axis hk ht.1.le, ← hσ'] at hL ⊢
  obtain ⟨D, hD, hD3, hD1, hD2⟩ := hasDerivAt_slabCoord_axis (axisAngle_side hσ hR hR').1 hL
  obtain ⟨c, hc, z, hq⟩ :=
    hasDerivAt_hopfSpace_axis_page isSupportedFamily_holeMotion hk ht.1.le
  have hd := deriv_axisRadius_pos (τ := t - 1) (by linarith [ht.1])
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨V, c', hV, hV3, hF⟩ := exists_velocity_split contMDiff_solidPoint
    (p := fun s => (0, 0, σ * axisRadius (s - 1))) (e := (0, 0, 1)) (v₀ := (0, 1, 0)) (μ := -c)
    (z := z) (mul_ne_zero hσ0 hd.ne')
    (((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((hasDerivAt_axisRadius_shift (by linarith [ht.1])).const_mul σ))).congr_deriv (by simp))
    (by rw [hopfSpace_side isSupportedFamily_holeMotion hk ht.1.le])
    (hq.congr_deriv (by simp)) (regular_axis hσ hR hR' ⟨hL.1, hL.2.trans (by norm_num)⟩).2
    ⟨hL.1, hL.2.trans (by norm_num)⟩ hl
    (hlog.congr_of_eventuallyEq (hev.symm.fun_comp sphereLog))
    (by simpa using hD)
  refine ⟨V, (-c) • D, c', hV.congr_of_eventuallyEq (hev.fun_comp slabCoord), hV3, ?_, ?_,
    fun hw => ?_, hF⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    nlinarith
  · simp [hD3]
  · have hz : Real.sin (π / 2 * crossingTurn (sphereLog (solidPoint (0, 0, σ * axisRadius (t - 1))))
        (-(Real.exp (sphereLog (solidPoint (0, 0, σ * axisRadius (t - 1)))) / 2))) = 0 := by
      rcases hw with hw | hw
      · simp [(crossingTurn_of_le hw).1]
      · simp [(crossingTurn_of_ge hw).1]
    simp [hD2 hz]

/-- **The framing over the legs of the second ball to the holes `1`, `2`.** -/
theorem exists_frame_hopfColeg_middle {k : ℕ} (hk : k = 1 ∨ k = 2) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) (-(1 / 16))) (hL : sphereLog (hopfColeg k t) ∈ Icc (0 : ℝ) 1) :
    ∃ (V N : ℝ × ℝ × ℝ) (c : ℝ), HasDerivAt (fun s => slabCoord (hopfColeg k s)) V t ∧ 0 < V.2.2 ∧
      0 < N.1 ∧
      N.2.2 = 0 ∧
      (sphereLog (hopfColeg k t) ≤ crossingHeight - 1 / 10 ∨
        crossingHeight + 1 / 10 ≤ sphereLog (hopfColeg k t) → N.2.1 = 0) ∧
      HasDerivAt (fun a => slabCoord (hopfCochart turnedMotion (a, holePlace k, t)))
        (N + c • V) (1 / 2) := by
  obtain ⟨hR, hR', -⟩ := axisRadius_mem (τ := -t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  obtain ⟨l, hl, hlog⟩ := exists_hasDerivAt_logRadius_hopfColeg hk ht
  have hσ := axisSide_cases k
  set σ := axisSide k with hσ'
  have hev : (fun s => hopfColeg k s) =ᶠ[𝓝 t]
      fun s => Manifold.sphereEquiv swapTori (solidPoint (0, 0, σ * axisRadius (-s))) :=
    (gt_mem_nhds ht.2).mono fun s hs => hopfColeg_axis hk hs.le
  rw [hopfColeg_axis hk ht.2.le, ← hσ'] at hL ⊢
  obtain ⟨D, hD, hD3, hD1, hD2⟩ := hasDerivAt_slabCoord_swap_axis (axisAngle_side hσ hR hR').1 hL
  have h1t : (17 : ℝ) / 16 ≤ 1 - t := by linarith [ht.2]
  obtain ⟨c, hc, z, hq⟩ := hasDerivAt_hopfSpace_axis_page isSupportedFamily_turnedMotion hk h1t
  have hd := deriv_axisRadius_pos (τ := -t) (by linarith [ht.2])
  have hσ0 : σ ≠ 0 := by rcases hσ with h | h <;> simp [h]
  obtain ⟨V, c', hV, hV3, hF⟩ := exists_velocity_split swap_contMDiff
    (p := fun s => (0, 0, σ * axisRadius (-s))) (e := (0, 0, 1)) (v₀ := (0, 1, 0)) (μ := -c)
    (z := z) (mul_ne_zero hσ0 (neg_ne_zero.2 hd.ne'))
    (((hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      ((hasDerivAt_axisRadius_neg (by linarith [ht.2])).const_mul σ))).congr_deriv (by simp))
    (by
      rw [hopfSpace_side isSupportedFamily_turnedMotion hk h1t, show 1 - t - 1 = -t by ring])
    (hq.congr_deriv (by simp))
    (regular_swap_axis hσ hR hR' ⟨le_trans (by norm_num) hL.1, hL.2⟩).2
    ⟨le_trans (by norm_num) hL.1, hL.2⟩ hl
    (hlog.congr_of_eventuallyEq (hev.symm.fun_comp sphereLog))
    (by simpa using hD)
  refine ⟨V, (-c) • D, c', hV.congr_of_eventuallyEq (hev.fun_comp slabCoord), hV3, ?_, ?_,
    fun hw => ?_, hF⟩
  · simp only [Prod.smul_fst, smul_eq_mul]
    nlinarith
  · simp [hD3]
  · have hz : Real.cos (π / 2 * crossingTurn
        (sphereLog (Manifold.sphereEquiv swapTori (solidPoint (0, 0, σ * axisRadius (-t)))))
        (-(1 / Real.exp (sphereLog (Manifold.sphereEquiv swapTori
          (solidPoint (0, 0, σ * axisRadius (-t)))))))) = 0 := by
      simp only [one_div (Real.exp _)]
      rcases hw with hw | hw
      · simp [(crossingTurn_of_le hw).2]
      · simp [(crossingTurn_of_ge hw).2]
    simp [hD2 hz]

/-- **The framing over the straight ribbon from the first ball.** -/
theorem exists_frame_hopfLeg_zero_middle {t : ℝ} (ht : t ∈ Ioc (17 / 16 : ℝ) 2)
    (hL : sphereLog (hopfLeg 0 t) ∈ Icc (-(7 / 100)) 1) :
    ∃ (V N : ℝ × ℝ × ℝ) (c : ℝ), HasDerivAt (fun s => slabCoord (hopfLeg 0 s)) V t ∧ 0 < V.2.2 ∧
      0 < N.1 ∧
      N.2.1 = 0 ∧ N.2.2 = 0 ∧
      HasDerivAt (fun a => slabCoord (hopfChart holeMotion (a, holePlace 0, t)))
        (N + c • V) (1 / 2) := by
  have hR := equatorRadius_pos (τ := t - 1) (by linarith [ht.1])
  obtain ⟨l, hl, hlog⟩ := exists_hasDerivAt_logRadius_hopfLeg_zero ht
  obtain ⟨d, hd, hE⟩ := exists_hasDerivAt_equatorRadius (τ := t - 1)
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hev : (fun s => hopfLeg 0 s) =ᶠ[𝓝 t]
      fun s => solidPoint (equatorRadius (s - 1), 0, 0) :=
    (lt_mem_nhds ht.1).mono fun s hs => hopfLeg_equator hs.le
  rw [hopfLeg_equator ht.1.le] at hL
  obtain ⟨v, hq, α, hα, β, hβ, hv2, hv3⟩ :=
    hasDerivAt_hopfSpace_equator isSupportedFamily_holeMotion holeMotion_one_centre ht.1.le
  obtain ⟨D, hD, hD3, hD2, k, hk, hD1⟩ := hasDerivAt_slabCoord_radius hR v.2.1 v.2.2 hL
  obtain ⟨hY, hZ, hpos⟩ := axisY_radius_pos hR
  have hw : pictureCoords (solidPoint (equatorRadius (t - 1), 0, 0)) =
      (0, axisFactor (equatorRadius (t - 1)) - 1, 0) := by rw [pictureCoords_axis, hY, hZ]
  obtain ⟨V, c', hV, hV3, hF⟩ := exists_velocity_split contMDiff_solidPoint
    (p := fun s => (equatorRadius (s - 1), 0, 0)) (e := (1, 0, 0)) (v₀ := (0, v.2.1, v.2.2))
    (μ := 1) (z := v.1) hd.ne'
    (((hE.comp_sub_const t 1).prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      (hasDerivAt_const t (0 : ℝ)))).congr_deriv (by simp))
    (by rw [hopfSpace_equator holeMotion_one_centre ht.1.le])
    (hq.congr_deriv (by simp [Prod.ext_iff]))
    (regular_ray (solidPoint_axis_fst_ne_one _ _) hw hpos hL).2
    hL hl
    (hlog.congr_of_eventuallyEq (hev.symm.fun_comp sphereLog))
    (hD.congr_of_eventuallyEq (Eventually.of_forall fun r =>
      congrArg (fun w => slabCoord (solidPoint w))
        (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))))
  have hu : v.2.2 = 0 := by
    obtain ⟨m, -, he⟩ := fderiv_holeMotion_centre_I 1
    simp [hv3, he]
  refine ⟨V, (1 : ℝ) • D, c', hV.congr_of_eventuallyEq (hev.fun_comp slabCoord), hV3, ?_,
    by simp [hD2 hu], ?_, hF⟩
  · rw [one_smul, hD1, hv2, mul_neg, neg_neg]
    exact mul_pos hk (mul_pos hα (im_fderiv_holeMotion_centre_I_pos 1))
  · simp [hD3]

/-- **The framing over the straight ribbon to the second ball.** -/
theorem exists_frame_hopfColeg_zero_middle {t : ℝ} (ht : t ∈ Ico (-1 : ℝ) (-(1 / 16)))
    (hL : sphereLog (hopfColeg 0 t) ∈ Icc (-(7 / 100)) 1) :
    ∃ (V N : ℝ × ℝ × ℝ) (c : ℝ), HasDerivAt (fun s => slabCoord (hopfColeg 0 s)) V t ∧ 0 < V.2.2 ∧
      0 < N.1 ∧
      N.2.1 = 0 ∧ N.2.2 = 0 ∧
      HasDerivAt (fun a => slabCoord (hopfCochart turnedMotion (a, holePlace 0, t)))
        (N + c • V) (1 / 2) := by
  have hR := equatorRadius_pos (τ := -t) (by linarith [ht.2])
  obtain ⟨l, hl, hlog⟩ := exists_hasDerivAt_logRadius_hopfColeg_zero ht
  obtain ⟨d, hd, hE⟩ := exists_hasDerivAt_equatorRadius (τ := -t)
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hE' : HasDerivAt (fun s => equatorRadius (-s)) (-d) t :=
    (HasDerivAt.comp (h₂ := equatorRadius) t hE (hasDerivAt_neg t)).congr_deriv (by ring)
  have hev : (fun s => hopfColeg 0 s) =ᶠ[𝓝 t]
      fun s => Manifold.sphereEquiv swapTori (solidPoint (equatorRadius (-s), 0, 0)) :=
    (gt_mem_nhds ht.2).mono fun s hs => hopfColeg_equator hs.le
  rw [hopfColeg_equator ht.2.le] at hL
  have h1t : (17 : ℝ) / 16 ≤ 1 - t := by linarith [ht.2]
  obtain ⟨v, hq, α, hα, β, hβ, hv2, hv3⟩ :=
    hasDerivAt_hopfSpace_equator isSupportedFamily_turnedMotion turnedMotion_one_centre h1t
  obtain ⟨D, hD, hD3, hD2, k, hk, hD1⟩ := hasDerivAt_slabCoord_swap_radius hR v.2.1 v.2.2 hL
  have hw := pictureCoords_swap_radius hR
  have hY := div_pos two_pos (axisY_radius_pos hR).2.2
  obtain ⟨V, c', hV, hV3, hF⟩ := exists_velocity_split swap_contMDiff
    (p := fun s => (equatorRadius (-s), 0, 0)) (e := (1, 0, 0)) (v₀ := (0, v.2.1, v.2.2))
    (μ := 1) (z := v.1) (neg_ne_zero.2 hd.ne')
    ((hE'.prodMk ((hasDerivAt_const t (0 : ℝ)).prodMk
      (hasDerivAt_const t (0 : ℝ)))).congr_deriv (by simp))
    (by rw [hopfSpace_equator turnedMotion_one_centre h1t, show 1 - t - 1 = -t by ring])
    (hq.congr_deriv (by simp [Prod.ext_iff]))
    (regular_ray (swap_axis_fst_ne_one (axisSquare_equator hR)) hw hY hL).2
    hL hl
    (hlog.congr_of_eventuallyEq (hev.symm.fun_comp sphereLog))
    (hD.congr_of_eventuallyEq (Eventually.of_forall fun r =>
      congrArg (fun w => slabCoord (Manifold.sphereEquiv swapTori (solidPoint w)))
        (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))))
  have hu : v.2.1 = 0 := by
    obtain ⟨m, -, he⟩ := fderiv_turnedMotion_centre_I 1
    rw [hv2, he, smoothStep_of_ge (by norm_num) le_rfl, one_mul, Real.cos_pi_div_two]
    simp
  refine ⟨V, (1 : ℝ) • D, c', hV.congr_of_eventuallyEq (hev.fun_comp slabCoord), hV3, ?_,
    by simp [hD2 hu], ?_, hF⟩
  · obtain ⟨m, hm, he⟩ := fderiv_turnedMotion_centre_I 1
    rw [one_smul, hD1, hv3, he]
    refine mul_pos hk (mul_pos hβ ?_)
    rw [smoothStep_of_ge (by norm_num) le_rfl, one_mul, Real.sin_pi_div_two, mul_one]
    exact hm
  · simp [hD3]

end Frames

end BordismPresentation.ModularFunctor

end
