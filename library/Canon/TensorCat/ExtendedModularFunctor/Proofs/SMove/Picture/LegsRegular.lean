/-
The ribbons of the picture of the S-move where the chart of the slab is regular.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Coupons
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.ExactZone
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.MiddleLegs
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.PulledCurves
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabPlane

/-!
# The legs in the image of the chart

The chart takes the slab onto an open part of the sphere, on which `slabCoord` is its smooth
inverse.  The six legs lie in this part and the charts of the two balls are smooth about them: up
to the height `9/8` a leg is near the centre, in the plane of the page and off the missing ray,
from there on it is on an axis, where the latitude keeps it off, or on the ray of the equator.
So the picture read through any diffeomorphism of space after the coordinates has the picture as
its image, and its curves and framings are smooth.

## Main results

* `BordismPresentation.ModularFunctor.isOpen_image_pictureChart`,
  `image_pictureChart_regular`.
* `BordismPresentation.ModularFunctor.legSupport_subset_image_pictureChart`.
* `BordismPresentation.ModularFunctor.image_pulledPicture_slabCoord`.
* `BordismPresentation.ModularFunctor.differentiableAt_slabCoord_hopfChart`,
  `differentiableAt_slabCoord_hopfCochart`.
* `BordismPresentation.ModularFunctor.exists_isOpen_contDiffOn_slabLeg`,
  `exists_isOpen_contDiffOn_slabColeg`.
-/

open Set Filter Function RibbonGraphB CategoryTheory MonoidalCategory
open DGGPR (sqRadius)
open DGGPR.Spanning (column coneSlab isOpen_coneSlab)
open scoped ContDiff Topology Manifold Real
open Metric (sphere)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

section Image

/-- The chart is a local diffeomorphism on the slab. -/
theorem isLocalDiffeomorphAt_pictureChart {q : ℝ × ℝ × ℝ} (hq : q ∈ coneSlab) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ pictureChart q := by
  obtain ⟨A, hA, -⟩ := preservesAt_pictureChart hq
  exact Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.mem_of_superset (isOpen_coneSlab.mem_nhds hq) fun p hp =>
      contMDiffOn_pictureChart.contMDiffAt (isOpen_coneSlab.mem_nhds hp))
    ((funext hA : ⇑A = _) ▸ A.bijective)

theorem pictureChart_slabCoord_of_mem (hx : x ∈ pictureChart '' coneSlab) :
    slabCoord x ∈ coneSlab ∧ pictureChart (slabCoord x) = x := by
  obtain ⟨q, hq, rfl⟩ := hx
  rw [slabCoord_pictureChart hq]
  exact ⟨hq, rfl⟩

/-- **The image of the slab is open and the coordinates are smooth on it.** -/
theorem image_pictureChart_regular (hx : x ∈ pictureChart '' coneSlab) :
    pictureChart '' coneSlab ∈ 𝓝 x ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord x := by
  obtain ⟨hq, he⟩ := pictureChart_slabCoord_of_mem hx
  have h := isLocalDiffeomorphAt_pictureChart hq
  have hcd := h.localInverse_contMDiffAt
  have hso := h.localInverse_open_source.mem_nhds h.localInverse_mem_source
  rw [he] at hcd hso
  have hi : h.localInverse x = slabCoord x := by
    have := h.localInverse_left_inv h.localInverse_mem_target
    rwa [he] at this
  have hev : ∀ᶠ y in 𝓝 x, y ∈ pictureChart '' coneSlab ∧ slabCoord y = h.localInverse y := by
    filter_upwards [hso, hcd.continuousAt.eventually_mem
      (isOpen_coneSlab.mem_nhds (hi.symm ▸ hq))] with y hy hy'
    have e := h.localInverse_right_inv hy
    refine ⟨⟨_, hy', e⟩, ?_⟩
    conv_lhs => rw [← e]
    exact slabCoord_pictureChart hy'
  exact ⟨hev.mono fun _ h => h.1, hcd.congr_of_eventuallyEq (hev.mono fun _ h => h.2)⟩

theorem isOpen_image_pictureChart : IsOpen (pictureChart '' coneSlab) :=
  isOpen_iff_mem_nhds.2 fun _ hx => (image_pictureChart_regular hx).1

/-- A point off the poles whose latitude is not that of the missing line is in the image. -/
theorem mem_image_of_latitude_ne (h0 : x.1 0 ≠ 1) (hW : pictureCoords x ≠ 0)
    (h : pictureLatitude (pictureCoords x) ≠ 1 / √2) : x ∈ pictureChart '' coneSlab := by
  refine ⟨_, slabCoord_mem_coneSlab hW, pictureChart_slabCoord h0 hW fun e => h ?_⟩
  have hc : 0 < Real.exp (pictureHeight (pictureCoords x)) / √(sqRadius (pictureCoords x)) :=
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (sqRadius_pos hW))
  have e' : pictureLatitude (pictureCoords x) =
      pictureLatitude (pictureTurn (pictureLift (pictureCoords x))) := by
    conv_rhs => rw [pictureTurn, pictureLatitude, sqRadius_turnAboutSecond]
    rw [← pictureLatitude_smul hc (pictureCoords x)]
    rfl
  set v := pictureTurn (pictureLift (pictureCoords x))
  have hs : 0 < sqRadius v := by
    show 0 < sqRadius (turnAboutSecond _ _)
    rw [sqRadius_turnAboutSecond]
    exact sqRadius_pos (pictureLift_ne_zero hW)
  rw [e', pictureLatitude]
  have hr := Real.sq_sqrt hs.le
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  rw [div_eq_iff (Real.sqrt_pos.2 two_pos).ne'] at e
  have hyz : v.2.1 = v.2.2 := by
    have : (√(sqRadius v) * √2) ^ 2 = 2 * sqRadius v := by rw [mul_pow, hr, h2]; ring
    rw [← e, sqRadius] at this
    nlinarith [sq_nonneg v.1, sq_nonneg (v.2.1 - v.2.2)]
  rw [div_eq_div_iff (Real.sqrt_pos.2 hs).ne' (Real.sqrt_pos.2 two_pos).ne', one_mul]
  refine mul_left_cancel₀ two_ne_zero ?_
  rw [← hyz] at e
  linear_combination √2 * e + √(sqRadius v) * h2

end Image

section Near

variable {a e : ℝ}

/-- Near the centre of the first ball, below or steeply above the axis. -/
theorem mem_image_of_small (h : a ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2) (hne : a ≠ 0 ∨ e ≠ 0)
    (hc : e ≤ 0 ∨ a ≤ e / 6) : solidPoint (a, 0, e) ∈ pictureChart '' coneSlab := by
  have hp0 : ((a, 0, e) : ℝ × ℝ × ℝ) ≠ 0 := by simpa [Prod.ext_iff, imp_iff_not_or] using hne
  have hp : a ^ 2 + (0 : ℝ) ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2 := by linarith
  obtain ⟨h0, -, hW, -⟩ := solidPoint_zone hp0 hp
  have hn : 0 < axisY (a, e) ^ 2 + axisZ (a, e) ^ 2 := by
    have := sqRadius_pos hW
    rwa [pictureCoords_axis, sqRadius_page] at this
  obtain ⟨h1, -⟩ := chart_slabCoord_page h0 hW one_pos (Y := axisY (a, e)) (Z := axisZ (a, e)) (by
    rw [pictureHeight_solidPoint hp0 hp, pictureAngle_of_le (by simp only [sqRadius]; linarith),
      turnAboutSecond_zero, pictureCoords_axis, one_mul, one_mul])
    (offRay_of_le hn (axis_offRay_of_small h hc))
  exact ⟨_, slabCoord_mem_coneSlab hW, h1⟩

/-- Near the centre of the second ball the same, if the front is turned with the back: close to
the centre or steep. -/
theorem mem_image_swap_of_small (h : a ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2) (hne : a ≠ 0 ∨ e ≠ 0)
    (hc : e ≤ 0 ∨ a ≤ e / 6) (hc' : a ^ 2 + e ^ 2 ≤ (131 / 1000) ^ 2 ∨ a ≤ 3 / 5 * |e|) :
    Manifold.sphereEquiv swapTori (solidPoint (a, 0, e)) ∈ pictureChart '' coneSlab := by
  have hp0 : ((a, 0, e) : ℝ × ℝ × ℝ) ≠ 0 := by simpa [Prod.ext_iff, imp_iff_not_or] using hne
  have hp : a ^ 2 + (0 : ℝ) ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2 := by linarith
  obtain ⟨-, -, hW₀, -⟩ := solidPoint_zone hp0 hp
  have hn : 0 < axisSquare (a, e) := by
    refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne' fun h' => hW₀ ?_
    obtain ⟨hY, hZ⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 h'
    rw [pictureCoords_axis, sq_eq_zero_iff.1 hY, sq_eq_zero_iff.1 hZ]
    rfl
  have hk : (0 : ℝ) < 2 / axisSquare (a, e) := div_pos two_pos hn
  have hv := pictureCoords_swap_axis hn
  have hW : pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e))) ≠ 0 := by
    intro e'
    rw [hv, Prod.ext_iff, Prod.ext_iff] at e'
    obtain ⟨h1, h2, -⟩ := e'
    simp only [Prod.fst_zero, Prod.snd_zero, mul_eq_zero, hk.ne', false_or] at h1 h2
    simp [axisSquare, h1, h2] at hn
  have hlat : pictureLatitude (pictureCoords (Manifold.sphereEquiv swapTori
      (solidPoint (a, 0, e)))) = axisY (a, e) / √(axisSquare (a, e)) := by
    rw [hv, show axisY (a, e) / √(axisSquare (a, e)) =
        axisY (a, e) / √(axisY (a, e) ^ 2 + axisZ (a, e) ^ 2) from rfl,
      ← (pictureLatitude_axisPlane (axisY (a, e)) (axisZ (a, e))).2,
      ← pictureLatitude_smul hk (axisZ (a, e), axisY (a, e), 0)]
    simp
  have hs : sqRadius ((a, 0, e) : ℝ × ℝ × ℝ) = a ^ 2 + e ^ 2 := by simp [sqRadius]
  have hΩ : pictureAngle (27 / 20 - (a ^ 2 + e ^ 2) / 20)
      (axisY (a, e) / √(axisSquare (a, e))) = π / 2 := by
    rw [pictureAngle_of_ge (by linarith)]
    have hfront : frontSwitch (axisY (a, e) / √(axisSquare (a, e))) *
        (1 - topStep (27 / 20 - (a ^ 2 + e ^ 2) / 20)) = 0 := by
      rcases hc' with h' | h'
      · rw [topStep, smoothStep_of_ge (by norm_num) (by linarith), sub_self, mul_zero]
      · have hl := latitude_lt_of_small h h' hn
        rw [axisSquare, frontSwitch, smoothStep_of_le (a := (9 / 10 : ℝ)) (by norm_num) hl.le,
          zero_mul]
    rw [hfront, sub_zero, mul_one]
  obtain ⟨h1, -⟩ := chart_slabCoord_page (swap_axis_fst_ne_one hn) hW hk
    (Y := axisY (a, e)) (Z := axisZ (a, e)) (by
      rw [pictureHeight_swapTori_solidPoint hp0 hp, hlat, hs, hΩ, hv]
      simp [turnAboutSecond])
    (offRay_of_le hn (axis_offRay_of_small h hc))
  exact ⟨_, slabCoord_mem_coneSlab hW, h1⟩

/-- On either axis short of the opposite centre. -/
theorem mem_image_axis (he : e ≠ 0) (he' : |bandHeight e| < 1) :
    solidPoint (0, 0, e) ∈ pictureChart '' coneSlab ∧
      Manifold.sphereEquiv swapTori (solidPoint (0, 0, e)) ∈ pictureChart '' coneSlab := by
  have hθ : Real.cos (axisAngle e) ≠ 1 := fun h => by
    have hz := (Real.cos_eq_one_iff_of_lt_of_lt (x := axisAngle e)
      (by rw [axisAngle]; nlinarith [(abs_lt.1 he').1, Real.pi_pos])
      (by rw [axisAngle]; nlinarith [(abs_lt.1 he').2, Real.pi_pos])).1 h
    rw [axisAngle, mul_eq_zero, bandHeight, div_eq_zero_iff, Real.arsinh_eq_zero_iff] at hz
    rcases hz with hz | hz | hz
    exacts [Real.two_pi_pos.ne' hz, he hz, bandWidth_pos.ne' hz]
  obtain ⟨hY, -, hneg⟩ := axisY_zero_neg hθ
  have hn : 0 < axisSquare (0, e) := by
    rw [axisSquare, hY]
    nlinarith [sq_nonneg (axisZ (0, e))]
  refine ⟨mem_image_of_latitude_ne (solidPoint_axis_fst_ne_one 0 e)
    (by rw [pictureCoords_axis]; exact (axisPlane_ne_zero hn).1) ?_,
    mem_image_of_latitude_ne (swap_axis_fst_ne_one hn) ?_ ?_⟩
  · rw [pictureCoords_axis, (pictureLatitude_axisPlane _ _).1]
    refine ne_of_lt (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg ?_ (Real.sqrt_nonneg _))
      (by positivity))
    rw [hY]
    linarith
  · rw [pictureCoords_swap_axis_zero hθ]
    simp [Prod.ext_iff]
  · rw [pictureCoords_swap_axis_zero hθ, pictureLatitude]
    exact ne_of_lt (lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (by norm_num)
      (Real.sqrt_nonneg _)) (by positivity))

/-- On either ray of the equator. -/
theorem mem_image_equator (ha : 0 < a) :
    solidPoint (a, 0, 0) ∈ pictureChart '' coneSlab ∧
      Manifold.sphereEquiv swapTori (solidPoint (a, 0, 0)) ∈ pictureChart '' coneSlab := by
  obtain ⟨hY, hZ, hpos⟩ := axisY_radius_pos ha
  have hone : (1 : ℝ) ≠ 1 / √2 := (div_lt_one (Real.sqrt_pos.2 two_pos)).2
    Real.one_lt_sqrt_two |>.ne'
  have key : ∀ {Y : ℝ}, 0 < Y → ((0, Y, 0) : ℝ × ℝ × ℝ) ≠ 0 ∧
      pictureLatitude ((0, Y, 0) : ℝ × ℝ × ℝ) = 1 := fun {Y} hY => ⟨by simp [hY.ne'], by
    simp [pictureLatitude, sqRadius, Real.sqrt_sq hY.le, hY.ne']⟩
  have hn : 0 < axisSquare (a, 0) := axisSquare_equator ha
  have h1 := key hpos
  have h2 := key (div_pos two_pos hpos)
  refine ⟨mem_image_of_latitude_ne (solidPoint_axis_fst_ne_one a 0) ?_ ?_,
    mem_image_of_latitude_ne (swap_axis_fst_ne_one hn) ?_ ?_⟩ <;>
    simp only [pictureCoords_axis, hY, hZ, pictureCoords_swap_radius ha]
  exacts [h1.1, by rw [h1.2]; exact hone, h2.1, by rw [h2.2]; exact hone]

end Near

section Paths

variable {Θ : ℝ → ℂ → ℂ}

/-- The directions of the page over real points up to just past the pole of the band are below
the axis or steeply above it. -/
theorem holeDir_real_steep {u : ℝ} (hu : u ≤ bandPole + 7 / 50) :
    (holeDir (u : ℂ)).2.2 ≤ 0 ∨ (holeDir (u : ℂ)).1 ≤ (holeDir (u : ℂ)).2.2 / 6 := by
  have hN : 0 ≤ ((u - bandZero) ^ 2 + (u - bandPole) ^ 2)⁻¹ := by positivity
  have hL : 86 / 100 ≤ limitOffset := by nlinarith [limitOffset_sq, limitOffset_mem.1]
  have hA : u - bandZero = u - bandPole + 2 * limitOffset := by
    rw [bandZero, bandPole]
    ring
  simp only [holeDir_apply, Complex.ofReal_re, Complex.ofReal_im, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_zero, mul_div_assoc]
  set δ := u - bandPole with hδ
  have h2 : δ ≤ 7 / 50 := by linarith
  rw [hA] at hN ⊢
  rcases le_total δ (-limitOffset) with h | h
  · refine Or.inl (mul_nonpos_of_nonneg_of_nonpos (by simpa using hN) ?_)
    nlinarith
  · refine Or.inr (mul_le_mul_of_nonneg_left ?_ (by simpa using hN))
    rcases le_total δ 0 with h0 | h0
    · nlinarith
    · nlinarith [mul_le_mul (show 86 / 50 + δ ≤ δ + 2 * limitOffset by linarith)
        (show (0.18 : ℝ) ≤ δ + 2 * limitOffset - 12 * δ by linarith) (by norm_num)
        (by linarith), mul_le_mul h2 h2 h0 (by norm_num)]

/-- The centre of the first hole is left of the origin during the straightening. -/
theorem holeMotion_centre_re (t : ℝ) : (holeMotion t (holeCoord 0)).re ≤ 0 := by
  obtain ⟨s, hs, h⟩ := exists_holeMotion_centre t
  obtain ⟨u, hu, he⟩ := bandMap_zero_mem
  have hneg : (holeCoord 0).re ≤ 0 := by
    show Real.log ‖bandMap (0 / 2)‖ / bandWidth ≤ 0
    refine div_nonpos_of_nonpos_of_nonneg ?_ bandWidth_pos.le
    rw [zero_div, he, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (bandRadius_pos.trans hu.1)]
    exact (Real.log_neg (bandRadius_pos.trans hu.1) hu.2).le
  rw [h.eq_of_nhds, holeSegment, holeParam_holeCoord (by simp), smul_zero, sub_zero,
    Complex.smul_re, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith [hs.2]) hneg

theorem holePlace_mem_Icc {k : ℕ} (hk : k < 3) : holePlace k ∈ Icc (0 : ℝ) (13 / 16) := by
  interval_cases k <;> norm_num [holePlace, wordPlacement, wordPos]

/-- The middle line over a place up to that of the third hole in the lower part, the lines over
the holes above. -/
def IsLegPlace (y t : ℝ) : Prop :=
  t ≤ 1 ∧ y ≤ 13 / 16 ∨ ∃ k < 3, y = holePlace k

/-- Up to the height `9/8` the direction of such a point is in the page, and below or behind. -/
theorem slabDir_legPlace (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (him : ∀ s, (Θ s (holeCoord 0)).im = 0) (hre : ∀ s, (Θ s (holeCoord 0)).re ≤ 0) {y t : ℝ}
    (hy : IsLegPlace y t) :
    (slabDir Θ (1 / 2, y, t)).2.1 = 0 ∧
      ((slabDir Θ (1 / 2, y, t)).2.2 ≤ 0 ∨
        (slabDir Θ (1 / 2, y, t)).1 ≤ (slabDir Θ (1 / 2, y, t)).2.2 / 6) := by
  rcases hy with ⟨ht, hy⟩ | ⟨k, hk, rfl⟩
  · refine ⟨slabDir_middle_cone hΘ y (by linarith), ?_⟩
    rw [slabDir_of_le hΘ (p := (1 / 2, y, t)) (show t ≤ 33 / 32 by linarith), holePlane_middle]
    refine holeDir_real_steep ?_
    have h := (wordPlacement 3).strictMono_profile.monotone
    have h2 := profileHomeo_symm_pos (k := 2) (by norm_num)
    rw [Homeomorph.symm_apply_eq, Placement.profileHomeo_apply] at h2
    refine le_trans (((wordPlacement 3).strictMono_profile.le_iff_le (b := (4 : ℝ))).1 ?_)
      (by linarith [(abs_le.1 bandShift_mem.2).1])
    rw [← Placement.profileHomeo_apply, Homeomorph.apply_symm_apply]
    norm_num [holePlace, wordPlacement, wordPos] at h2 ⊢
    linarith
  refine ⟨slabDir_middle_hole hΘ him hk t, ?_⟩
  interval_cases k
  · refine Or.inl ?_
    rw [slabDir_first _ _ (by norm_num)]
    simp only [sub_self, Complex.ofReal_zero, zero_mul, bandDir, Prod.smul_snd, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 (Real.cosh_pos _).le)
      (Real.sinh_nonpos_iff.2 (mul_nonpos_of_nonneg_of_nonpos bandWidth_pos.le (hre _)))
  · exact Or.inl (by linarith [(slabDir_hole_polar hΘ t).1, Real.sqrt_nonneg 3])
  · rw [slabDir_hole hΘ (Or.inr rfl) _ _ (by norm_num)]
    simp only [sub_self, zero_div, Complex.ofReal_zero, zero_mul, add_zero,
      show ((2 : ℕ) = 1) = False by simp, if_false]
    refine holeDir_real_steep ?_
    obtain ⟨s0, s1⟩ := smoothStep_shell_mem (t - 1)
    obtain ⟨b1, b2⟩ := abs_le.1 bandShift_mem.2
    push_cast
    nlinarith

/-- Up to the height `9/8` such a point is at the distance `t/8` along its direction. -/
theorem hopfChart_legPlace (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (him : ∀ s, (Θ s (holeCoord 0)).im = 0) (hre : ∀ s, (Θ s (holeCoord 0)).re ≤ 0) {y t : ℝ}
    (hy : IsLegPlace y t) (ht : t ∈ Ioc (0 : ℝ) (9 / 8)) :
    ∃ a e : ℝ, hopfChart Θ (1 / 2, y, t) = solidPoint (a, 0, e) ∧ a ^ 2 + e ^ 2 = (t / 8) ^ 2 ∧
      (a ≠ 0 ∨ e ≠ 0) ∧ (e ≤ 0 ∨ a ≤ e / 6) ∧
      a = t / 8 * (slabDir Θ (1 / 2, y, t)).1 ∧ e = t / 8 * (slabDir Θ (1 / 2, y, t)).2.2 := by
  obtain ⟨h0, hq⟩ := slabDir_legPlace hΘ him hre hy
  set d := slabDir Θ (1 / 2, y, t)
  have hu : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1 := slabDir_mem _
  rw [h0] at hu
  have ht8 : 0 < t / 8 := by linarith [ht.1]
  refine ⟨t / 8 * d.1, t / 8 * d.2.2, ?_, by linear_combination (t / 8) ^ 2 * hu, ?_, ?_, rfl, rfl⟩
  · rw [hopfChart, hopfSpace_eq_ray hΘ (p := (1 / 2, y, t)) ht.2]
    congr 1
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    show t / 8 * d.2.1 = 0
    rw [h0, mul_zero]
  · simp only [ne_eq, mul_eq_zero, ht8.ne', false_or]
    by_contra h
    push Not at h
    simp [h.1, h.2] at hu
  · rcases le_total d.2.2 0 with h | h
    · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos ht8.le h)
    · rcases hq with h' | h'
      · exact Or.inl (mul_nonpos_of_nonneg_of_nonpos ht8.le h')
      · exact Or.inr ((mul_le_mul_of_nonneg_left h' ht8.le).trans_eq (by ring))

/-- From the height `17/16` on the lines over the holes are on an axis or on the equator's ray. -/
theorem hopfChart_holePlace (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) {k : ℕ} (hk : k < 3) {t : ℝ}
    (ht : t ∈ Icc (17 / 16 : ℝ) (25 / 12)) :
    (∃ a > 0, hopfChart Θ (1 / 2, holePlace k, t) = solidPoint (a, 0, 0)) ∨
      ∃ e, e ≠ 0 ∧ |bandHeight e| < 1 ∧
        hopfChart Θ (1 / 2, holePlace k, t) = solidPoint (0, 0, e) := by
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact Or.inl ⟨equatorRadius (t - 1), equatorRadius_pos (by linarith [ht.1]),
      by rw [hopfChart, hopfSpace_equator hc ht.1]⟩
  have hτ : 0 ≤ t - 1 := by linarith [ht.1]
  have hR : 0 < axisRadius (t - 1) := shellRadius_pos (by simp [unitDirs]) hτ
  have hb : bandHeight (axisRadius (t - 1)) < 1 := by
    rcases le_total (t - 1) 1 with h | h
    · have h' := strictMono_bandHeight.monotone (axisRadius_mem ⟨hτ, h⟩).2.1
      rw [bandHeight_sqrt_three] at h'
      linarith
    · rw [axisRadius_eq_of_ge (by linarith), faceProfile,
        mul_div_cancel₀ _ (Real.sqrt_pos.2 three_pos).ne',
        show bandWidth / 2 * (1 - (1 - (t - 1)) / 64) =
          bandWidth * ((1 - (1 - (t - 1)) / 64) / 2) by ring, bandHeight_sinh]
      linarith [ht.2]
  have hb0 : 0 < bandHeight (axisRadius (t - 1)) := by
    have := strictMono_bandHeight hR
    rwa [show bandHeight 0 = 0 by simp [bandHeight]] at this
  refine Or.inr ⟨axisSide k * axisRadius (t - 1), ?_, ?_, ?_⟩
  · rcases axisSide_cases k with h | h <;> rw [h] <;> simp [hR.ne']
  · rcases axisSide_cases k with h | h <;>
      simp only [h, one_mul, neg_one_mul, bandHeight_neg, abs_neg, abs_of_pos hb0, hb]
  · rw [hopfChart, hopfSpace_side hΘ (by omega) ht.1]

/-- **A leg of the first ball is in the image of the slab.** -/
theorem hopfChart_mem_image (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) (him : ∀ s, (Θ s (holeCoord 0)).im = 0)
    (hre : ∀ s, (Θ s (holeCoord 0)).re ≤ 0) {y t : ℝ} (hy : IsLegPlace y t)
    (ht : t ∈ Ioc (0 : ℝ) (25 / 12)) :
    hopfChart Θ (1 / 2, y, t) ∈ pictureChart '' coneSlab := by
  rcases le_or_gt t (9 / 8) with h | h
  · obtain ⟨a, e, he, hn, hne, hq, -⟩ := hopfChart_legPlace hΘ him hre hy ⟨ht.1, h⟩
    rw [he]
    refine mem_image_of_small ?_ hne hq
    rw [hn]
    exact pow_le_pow_left₀ (by linarith [ht.1]) (by linarith) 2
  rcases hy with ⟨h', -⟩ | ⟨k, hk, rfl⟩
  · linarith
  rcases hopfChart_holePlace hΘ hc hk ⟨by linarith, ht.2⟩ with ⟨a, ha, he⟩ | ⟨e, h1, h2, he⟩
  · rw [he]
    exact (mem_image_equator ha).1
  · rw [he]
    exact (mem_image_axis h1 h2).1

/-- **A leg of the second ball is in the image of the slab**, if the centre of the first hole has
reached the axis half way. -/
theorem swap_hopfChart_mem_image (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : ∀ s, 1 / 2 ≤ s → Θ s (holeCoord 0) = 0) (him : ∀ s, (Θ s (holeCoord 0)).im = 0)
    (hre : ∀ s, (Θ s (holeCoord 0)).re ≤ 0) {y t : ℝ} (hy : IsLegPlace y t)
    (ht : t ∈ Ioc (0 : ℝ) (25 / 12)) :
    Manifold.sphereEquiv swapTori (hopfChart Θ (1 / 2, y, t)) ∈ pictureChart '' coneSlab := by
  rcases le_or_gt t (9 / 8) with h | h
  · obtain ⟨a, e, he, hn, hne, hq, ha, he'⟩ := hopfChart_legPlace hΘ him hre hy ⟨ht.1, h⟩
    rw [he]
    have hsmall : a ^ 2 + e ^ 2 ≤ (9 / 64) ^ 2 := by
      rw [hn]
      exact pow_le_pow_left₀ (by linarith [ht.1]) (by linarith) 2
    rcases le_or_gt (t / 8) (131 / 1000) with h8 | h8
    · exact mem_image_swap_of_small hsmall hne hq (Or.inl (by
        rw [hn]
        exact pow_le_pow_left₀ (by linarith [ht.1]) h8 2))
    rcases hy with ⟨h', -⟩ | ⟨k, hk, rfl⟩
    · linarith
    rcases Nat.eq_zero_or_pos k with rfl | h0
    · have hs : 1 / 2 ≤ smoothStep (1 / 32) (1 / 16) (t - 1) := by
        rw [← smoothStep_midpoint (show (1 / 32 : ℝ) < 1 / 16 by norm_num)]
        exact monotone_smoothStep (by norm_num) (by linarith)
      have hd : slabDir Θ (1 / 2, holePlace 0, t) = (1, 0, 0) := by
        rw [slabDir_first _ _ (by norm_num)]
        simp only [sub_self, Complex.ofReal_zero, zero_mul, hc _ hs]
        simp [bandDir]
      rw [hd] at ha he'
      rw [ha, he', mul_one, mul_zero]
      exact (mem_image_equator (by linarith [ht.1])).2
    · refine mem_image_swap_of_small hsmall hne hq (Or.inr ?_)
      have hd : ∀ j : ℕ, j = 1 ∨ j = 2 → √3 / 2 ≤ |(slabDir Θ (1 / 2, holePlace j, t)).2.2| := by
        rintro j (rfl | rfl)
        · exact le_trans (by linarith [(slabDir_hole_polar hΘ t).1]) (neg_le_abs _)
        · exact ((slabDir_hole_polar hΘ t).2).trans (le_abs_self _)
      set d := slabDir Θ (1 / 2, holePlace k, t)
      have hu : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1 := slabDir_mem _
      have h3 := hd k (by omega)
      have hd1 : d.1 ≤ 3 / 5 * |d.2.2| := by
        have := pow_le_pow_left₀ (by positivity) h3 2
        rw [div_pow, Real.sq_sqrt zero_le_three, sq_abs] at this
        nlinarith [sq_nonneg d.2.1, abs_nonneg d.2.2, sq_abs d.2.2,
          Real.le_sqrt_of_sq_le (show (17 / 10 : ℝ) ^ 2 ≤ 3 by norm_num)]
      rw [ha, he', abs_mul, abs_of_pos (show 0 < t / 8 by linarith [ht.1]), mul_left_comm]
      exact mul_le_mul_of_nonneg_left hd1 (by linarith [ht.1])
  rcases hy with ⟨h', -⟩ | ⟨k, hk, rfl⟩
  · linarith
  rcases hopfChart_holePlace hΘ (hc 1 (by norm_num)) hk ⟨by linarith, ht.2⟩ with
    ⟨a, ha, he⟩ | ⟨e, h1, h2, he⟩
  · rw [he]
    exact (mem_image_equator ha).2
  · rw [he]
    exact (mem_image_axis h1 h2).2

/-- A pressed radius times directions is smooth about a point in the direction of the equator. -/
theorem eventually_contDiffAt_pressedRay {D : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {τ : ℝ × ℝ × ℝ → ℝ}
    {p₀ : ℝ × ℝ × ℝ} {c : ℝ} (hc0 : 0 ≤ c) (hτ : ContDiff ℝ ∞ τ) (hτ0 : τ p₀ = c)
    (hD : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ D p) (hD0 : D p₀ = (1, 0, 0)) :
    ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ (fun p => pressMap (shellRadius (τ p) (D p) • D p)) p := by
  have hcone : ((1, 0, 0) : ℝ × ℝ × ℝ) ∈ axisCones :=
    Or.inr (show 4 * |(0 : ℝ)| < axisDist (1, 0, 0) by simp [axisDist])
  have h1 := hD.self_of_nhds.continuousAt.eventually_mem
    (isOpen_axisCones.mem_nhds (hD0 ▸ hcone))
  have h2 : ∀ᶠ p in 𝓝 p₀, ContDiffAt ℝ ∞ (fun p => shellRadius (τ p) (D p) • D p) p := by
    filter_upwards [hD, h1] with p hp hp'
    exact ContDiffAt.fun_smul (ContDiffAt.comp (g := fun q : ℝ × ℝ × ℝ × ℝ => shellRadius q.1 q.2)
      (f := fun p => (τ p, D p)) p (contDiffAt_shellRadius hp') (hτ.contDiffAt.prodMk hp)) hp
  have hz : shellRadius (τ p₀) (D p₀) • D p₀ ∈ axisCones := by
    rw [hτ0, hD0]
    exact smul_mem_axisCones (shellRadius_pos (by simp [unitDirs]) hc0) hcone
  filter_upwards [h2, h2.self_of_nhds.continuousAt.eventually_mem (isOpen_axisCones.mem_nhds hz)]
    with p hp hp'
  exact ContDiffAt.comp (g := pressMap) (f := fun p => shellRadius (τ p) (D p) • D p) p
    (contDiffAt_pressMap_cones hp') hp

/-- Past the face the chart is smooth about the ray of the equator. -/
theorem eventually_contMDiffAt_hopfChart_equator (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) {t : ℝ} (h2 : 2 < t) :
    ∀ᶠ p in 𝓝 ((1 / 2, holePlace 0, t) : ℝ × ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfChart Θ) p := by
  set D : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p =>
    bandDir (Θ (smoothStep (1 / 32) (1 / 16) (p.2.2 - 1))
      (holeCoord (2 * holePlane (p.1, p.2.1))))
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => 2 * holePlane (p.1, p.2.1) :=
    contDiff_const.mul (contDiff_holePlane.comp (contDiff_fst.prodMk contDiff_snd.fst))
  have hnorm : ∀ᶠ p in 𝓝 ((1 / 2, holePlace 0, t) : ℝ × ℝ × ℝ),
      ‖2 * holePlane (p.1, p.2.1)‖ < 1 := by
    refine (continuous_norm.comp hw.continuous).continuousAt.eventually_lt continuousAt_const ?_
    simp only [Function.comp_apply, holePlane_holePlace (k := 0) (by norm_num)]
    simp
  have hD : ∀ᶠ p in 𝓝 ((1 / 2, holePlace 0, t) : ℝ × ℝ × ℝ), ContDiffAt ℝ ∞ D p := by
    filter_upwards [hnorm] with p hp
    exact contDiff_bandDir.contDiffAt.comp p (ContDiffAt.comp (g := Function.uncurry Θ)
      (f := fun p : ℝ × ℝ × ℝ => (smoothStep (1 / 32) (1 / 16) (p.2.2 - 1),
        holeCoord (2 * holePlane (p.1, p.2.1)))) p hΘ.1.contDiffAt
      ((((contDiff_smoothStep (1 / 32) (1 / 16)).comp
        ((contDiff_snd (E := ℝ) (F := ℝ × ℝ)).snd.sub contDiff_const)).contDiffAt).prodMk
          (ContDiffAt.comp (g := holeCoord) p (contDiffAt_holeCoord hp.le) hw.contDiffAt)))
  have hD0 : D (1 / 2, holePlace 0, t) = (1, 0, 0) := by
    simp only [D, holePlane_holePlace (k := 0) (by norm_num),
      shellTime_of_ge (show 1 / 16 ≤ t - 1 by linarith)]
    simp [hc, bandDir]
  have hmem := eventually_contDiffAt_pressedRay (show 0 ≤ t - 1 by linarith) (D := D)
    ((contDiff_snd (E := ℝ) (F := ℝ × ℝ)).snd.sub contDiff_const) rfl hD hD0
  have heq : ∀ᶠ p in 𝓝 ((1 / 2, holePlace 0, t) : ℝ × ℝ × ℝ),
      hopfChart Θ p = solidPoint (pressMap (shellRadius (p.2.2 - 1) (D p) • D p)) := by
    filter_upwards [hnorm, continuous_snd.snd.continuousAt.eventually_mem
      (Ioi_mem_nhds (show (1 : ℝ) < t by linarith))] with p hp hp'
    rw [hopfChart, hopfSpace_eq_shell hp', slabDir]
    have hd := hopfDir_first (Θ := Θ) (smoothStep (1 / 32) (1 / 16) (p.2.2 - 1)) hp.le
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hd
    rw [hd]
  filter_upwards [hmem, heq.eventually_nhds] with p hp hp'
  exact ((contMDiff_solidPoint _).comp p hp.contMDiffAt).congr_of_eventuallyEq hp'

/-- About such a point the chart of the first ball is smooth. -/
theorem eventually_contMDiffAt_hopfChart_legPlace (hΘ : Manifold.IsSupportedFamily holeSquare Θ)
    (hc : Θ 1 (holeCoord 0) = 0) {y t : ℝ} (hy : IsLegPlace y t)
    (ht : 0 < t) :
    ∀ᶠ p in 𝓝 ((1 / 2, y, t) : ℝ × ℝ × ℝ),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfChart Θ) p := by
  rcases lt_or_ge t (33 / 32) with hlo | hhi
  · filter_upwards [(isOpen_lt continuous_snd.snd continuous_const).mem_nhds
      (show ((1 / 2, y, t) : ℝ × ℝ × ℝ) ∈ {p : ℝ × ℝ × ℝ | p.2.2 < 33 / 32} from hlo)] with p hp
    exact contMDiffAt_hopfChart hΘ hp
  rcases hy with ⟨h', -⟩ | ⟨k, hk, rfl⟩
  · linarith
  have e : ((1 / 2, holePlace k, t) : ℝ × ℝ × ℝ) = trackPlace k (0, t) := by
    simp [trackPlace, holePlace]
  rcases le_or_gt t 2 with h2 | h2
  · obtain ⟨P, hp, heq⟩ := isLocalDiffeomorphAt_hopfChart_trackPlace hΘ hc ⟨k, hk⟩ ⟨ht, h2⟩
    rw [e]
    filter_upwards [P.open_source.mem_nhds hp] with p hp'
    exact ((P.contMDiffOn_toFun.contMDiffAt (P.open_source.mem_nhds hp')).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (P.open_source.mem_nhds hp') heq))
  rcases Nat.eq_zero_or_pos k with rfl | h0
  · exact eventually_contMDiffAt_hopfChart_equator hΘ hc h2
  · -- past the face the other two are middle lines of the column
    have key : ∀ a b c : ℝ,
        (∀ᶠ p in 𝓝 (uprightLine (holePlace k) t),
          hopfChart Θ p = hopfColumn (affineRead (holePlace k) a b c p)) →
        ∀ᶠ p in 𝓝 ((1 / 2, holePlace k, t) : ℝ × ℝ × ℝ),
          ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfChart Θ) p := fun a b c h => by
      have hd : ContDiff ℝ ∞ (affineRead (holePlace k) a b c) := by
        unfold affineRead
        fun_prop
      have hz : (arcPlace (1 / 4) (affineRead (holePlace k) a b c (1 / 2, holePlace k, t))).1
          = 0 := by
        simp [arcPlace, affineRead]
      have hA : Continuous fun p => (arcPlace (1 / 4) (affineRead (holePlace k) a b c p)).1 :=
        (arcDiffeo.continuous.comp hd.continuous).fst
      filter_upwards [(show ∀ᶠ p in 𝓝 ((1 / 2, holePlace k, t) : ℝ × ℝ × ℝ),
          hopfChart Θ p = hopfColumn (affineRead (holePlace k) a b c p) from h).eventually_nhds,
        (continuous_norm.comp hA).continuousAt.eventually_lt continuousAt_const
          (show ‖(arcPlace (1 / 4) (affineRead (holePlace k) a b c (1 / 2, holePlace k, t))).1‖
            < 1 / 4 by rw [hz]; norm_num)] with p hp hp'
      refine (ContMDiffAt.comp (g := hopfColumn) p ?_
        hd.contMDiff.contMDiffAt).congr_of_eventuallyEq hp
      exact ContMDiffAt.comp (g := columnPoint) (f := arcDiffeo)
        (affineRead (holePlace k) a b c p)
        (isLocalDiffeomorphAt_columnPoint (w := (arcPlace (1 / 4)
          (affineRead (holePlace k) a b c p)).1) hp'
            (arcPlace (1 / 4) (affineRead (holePlace k) a b c p)).2).contMDiffAt
        arcDiffeo.contMDiff.contMDiffAt
    obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
    · exact key _ _ _ (eventually_hopfColumn_read_one hΘ (by linarith))
    · exact key _ _ _ (eventually_hopfColumn_read_two hΘ (by linarith))

end Paths

section Legs

theorem legPath_eq (k : ℕ) (t : ℝ) :
    legPath k t = (1 / 2, (legPath k t).2.1, t) := rfl

theorem isLegPlace_legPath {k : ℕ} (hk : k < 3) (t : ℝ) :
    IsLegPlace (legPath k t).2.1 t := by
  rcases le_or_gt t 1 with h | h
  · refine Or.inl ⟨h, ?_⟩
    obtain ⟨h1, h2⟩ := holePlace_mem_Icc hk
    have h3 := smoothStep_nonneg (1 / 3) (2 / 3) (24 * t - 14)
    have h4 := smoothStep_le_one (1 / 3) (2 / 3) (24 * t - 14)
    simp only [legPath]
    nlinarith
  · exact Or.inr ⟨k, hk, by rw [legPath_of_ge k (by linarith)]⟩

theorem isLegPlace_colegPath {k : ℕ} (hk : k < 3) (t : ℝ) :
    IsLegPlace (colegPath k t).2.1 (1 - t) := by
  rcases le_or_gt (1 - t) 1 with h | h
  · refine Or.inl ⟨h, ?_⟩
    obtain ⟨h1, h2⟩ := holePlace_mem_Icc hk
    have h3 := smoothStep_nonneg (1 / 3) (2 / 3) (3 * t)
    have h4 := smoothStep_le_one (1 / 3) (2 / 3) (3 * t)
    simp only [colegPath]
    nlinarith
  · exact Or.inr ⟨k, hk, by rw [colegPath_of_le k (by linarith)]⟩

theorem flipHeight_colegPath (k : ℕ) (t : ℝ) :
    CGP.UnitBall.flipHeight (colegPath k t) = (1 / 2, (colegPath k t).2.1, 1 - t) := rfl

theorem turnedMotion_centre_re (s : ℝ) : (turnedMotion s (holeCoord 0)).re ≤ 0 := by
  rw [turnedMotion_centre]
  exact holeMotion_centre_re _

theorem turnedMotion_centre_of_ge {s : ℝ} (hs : 1 / 2 ≤ s) :
    turnedMotion s (holeCoord 0) = 0 := by
  rw [turnedMotion_centre, smoothStep_of_ge (by norm_num) hs, holeMotion_one_centre]

variable {k : ℕ} {t : ℝ}

/-- **The legs of the first ball are in the image of the slab.** -/
theorem hopfLeg_mem_image (hk : k < 3) (ht : t ∈ Icc (7 / 12 : ℝ) (25 / 12)) :
    hopfLeg k t ∈ pictureChart '' coneSlab := by
  rw [hopfLeg, legPath_eq]
  exact hopfChart_mem_image isSupportedFamily_holeMotion holeMotion_one_centre
    holeMotion_centre_im holeMotion_centre_re (isLegPlace_legPath hk t)
    ⟨by linarith [ht.1], ht.2⟩

/-- **The legs of the second ball are in the image of the slab.** -/
theorem hopfColeg_mem_image (hk : k < 3) (ht : t ∈ Icc (-(13 / 12) : ℝ) (1 / 3)) :
    hopfColeg k t ∈ pictureChart '' coneSlab := by
  rw [hopfColeg, hopfCochart, flipHeight_colegPath]
  exact swap_hopfChart_mem_image isSupportedFamily_turnedMotion
    (fun _ hs => turnedMotion_centre_of_ge hs) turnedMotion_centre_im turnedMotion_centre_re
    (isLegPlace_colegPath hk t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem legSupport_subset_image_pictureChart : legSupport ⊆ pictureChart '' coneSlab := by
  rintro _ (((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) |
    ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩))
  · exact hopfLeg_mem_image (by norm_num) ⟨hs.1, by linarith [hs.2]⟩
  · exact hopfLeg_mem_image (by norm_num) hs
  · exact hopfLeg_mem_image (by norm_num) ⟨hs.1, by linarith [hs.2]⟩
  · exact hopfColeg_mem_image (by norm_num) ⟨by linarith [hs.1], hs.2⟩
  · exact hopfColeg_mem_image (by norm_num) hs
  · exact hopfColeg_mem_image (by norm_num) ⟨by linarith [hs.1], hs.2⟩

/-- About a leg the chart of the first ball is smooth. -/
theorem eventually_contMDiffAt_hopfChart_legPath (hk : k < 3)
    (ht : 0 < t) :
    ∀ᶠ p in 𝓝 (legPath k t),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfChart holeMotion) p := by
  rw [legPath_eq]
  exact eventually_contMDiffAt_hopfChart_legPlace isSupportedFamily_holeMotion
    holeMotion_one_centre (isLegPlace_legPath hk t) ht

/-- About a leg the chart of the second ball is smooth. -/
theorem eventually_contMDiffAt_hopfCochart_colegPath (hk : k < 3)
    (ht : t < 1) :
    ∀ᶠ p in 𝓝 (colegPath k t),
      ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ (hopfCochart turnedMotion) p := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := eventually_contMDiffAt_hopfChart_legPlace isSupportedFamily_turnedMotion
    (turnedMotion_centre_of_ge (by norm_num : (1 / 2 : ℝ) ≤ 1)) (isLegPlace_colegPath hk t)
    (t := 1 - t) (by linarith)
  rw [← flipHeight_colegPath] at h
  filter_upwards [CGP.UnitBall.contDiff_flipHeight.continuous.continuousAt.eventually h] with p hp
  exact (((Manifold.contMDiff_sphereEquiv (n := 3) swapTori).of_le le_top) _).comp p
    (hp.comp p CGP.UnitBall.contDiff_flipHeight.contMDiff.contMDiffAt)

/-- A map into the image of the slab read in the coordinates is smooth. -/
theorem contDiffAt_slabCoord_comp {F : ℝ × ℝ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {p : ℝ × ℝ × ℝ} (hF : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) ∞ F p)
    (hp : F p ∈ pictureChart '' coneSlab) : ContDiffAt ℝ ∞ (slabCoord ∘ F) p :=
  ((image_pictureChart_regular hp).2.comp p hF).contDiffAt

theorem eventually_contDiffAt_slabCoord_hopfChart (hk : k < 3)
    (ht : t ∈ Icc (7 / 12 : ℝ) (25 / 12)) :
    ∀ᶠ p in 𝓝 (legPath k t), ContDiffAt ℝ ∞ (slabCoord ∘ hopfChart holeMotion) p := by
  have h := eventually_contMDiffAt_hopfChart_legPath hk (show 0 < t by linarith [ht.1])
  filter_upwards [h, h.self_of_nhds.continuousAt.eventually_mem
    (isOpen_image_pictureChart.mem_nhds (hopfLeg_mem_image hk ht))] with p hp hp'
  exact contDiffAt_slabCoord_comp hp hp'

theorem eventually_contDiffAt_slabCoord_hopfCochart (hk : k < 3)
    (ht : t ∈ Icc (-(13 / 12) : ℝ) (1 / 3)) :
    ∀ᶠ p in 𝓝 (colegPath k t), ContDiffAt ℝ ∞ (slabCoord ∘ hopfCochart turnedMotion) p := by
  have h := eventually_contMDiffAt_hopfCochart_colegPath hk (show t < 1 by linarith [ht.2])
  filter_upwards [h, h.self_of_nhds.continuousAt.eventually_mem
    (isOpen_image_pictureChart.mem_nhds (hopfColeg_mem_image hk ht))] with p hp hp'
  exact contDiffAt_slabCoord_comp hp hp'

/-- The hypothesis of `pulledPicture_eq_curves` on the legs. -/
theorem differentiableAt_slabCoord_hopfChart (k : Fin 3) :
    ∀ t ∈ Icc (7 / 12 : ℝ) (25 / 12),
      DifferentiableAt ℝ (slabCoord ∘ hopfChart holeMotion) (legPath k t) := fun _ ht =>
  (eventually_contDiffAt_slabCoord_hopfChart k.2 ht).self_of_nhds.differentiableAt (by simp)

/-- The hypothesis of `pulledPicture_eq_curves` on the legs of the second ball. -/
theorem differentiableAt_slabCoord_hopfCochart (k : Fin 3) :
    ∀ t ∈ Icc (-(13 / 12) : ℝ) (1 / 3),
      DifferentiableAt ℝ (slabCoord ∘ hopfCochart turnedMotion) (colegPath k t) := fun _ ht =>
  (eventually_contDiffAt_slabCoord_hopfCochart k.2 ht).self_of_nhds.differentiableAt (by simp)

/-- A curve in the slab read by a map smooth about it is smooth about an interval, with the
derivative of the map along it. -/
theorem exists_isOpen_contDiffOn_read {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) {s : Set ℝ} (h : ∀ t ∈ s, ∀ᶠ p in 𝓝 (γ t), ContDiffAt ℝ ∞ f p) :
    ∃ U, IsOpen U ∧ s ⊆ U ∧ ContDiffOn ℝ ∞ (f ∘ γ) U ∧
      ContDiffOn ℝ ∞ (fun t => fderiv ℝ f (γ t) (1, 0, 0)) U := by
  set V := interior {p | ContDiffAt ℝ ∞ f p}
  have hf : ContDiffOn ℝ ∞ f V := fun p hp =>
    (show ContDiffAt ℝ ∞ f p from interior_subset hp).contDiffWithinAt
  refine ⟨γ ⁻¹' V, isOpen_interior.preimage hγ.continuous,
    fun t ht => mem_interior_iff_mem_nhds.2 (h t ht),
    hf.comp hγ.contDiffOn Subset.rfl, ?_⟩
  exact ((hf.fderiv_of_isOpen isOpen_interior (by simp)).comp hγ.contDiffOn Subset.rfl).clm_apply
    contDiffOn_const

/-- **The ribbons of the first ball in the slab and their framings are smooth.** -/
theorem exists_isOpen_contDiffOn_slabLeg (hk : k < 3) :
    ∃ U, IsOpen U ∧ Icc (7 / 12 : ℝ) (25 / 12) ⊆ U ∧ ContDiffOn ℝ ∞ (slabLeg k) U ∧
      ContDiffOn ℝ ∞ (slabLegFraming k) U :=
  exists_isOpen_contDiffOn_read (contDiff_legPath k)
    fun _ ht => eventually_contDiffAt_slabCoord_hopfChart hk ht

/-- **The ribbons of the second ball in the slab and their framings are smooth.** -/
theorem exists_isOpen_contDiffOn_slabColeg (hk : k < 3) :
    ∃ U, IsOpen U ∧ Icc (-(13 / 12) : ℝ) (1 / 3) ⊆ U ∧ ContDiffOn ℝ ∞ (slabColeg k) U ∧
      ContDiffOn ℝ ∞ (slabColegFraming k) U :=
  exists_isOpen_contDiffOn_read (contDiff_colegPath k)
    fun _ ht => eventually_contDiffAt_slabCoord_hopfCochart hk ht

end Legs

section Picture

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
  {V X X' Y Y' : C}

/-- **The picture read in the slab through a diffeomorphism of space has the picture as image.** -/
theorem image_pulledPicture_slabCoord
    (Φ : Diffeomorph 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ) ∞)
    {B B' : Boundary C} {Da : Diagram (Boundary.empty : Boundary C) B}
    {Db : Diagram B' (Boundary.empty : Boundary C)}
    (u : RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)) ⟶
      RibbonDiagramB.obj (wordRow [V, X, X']))
    (hDa : Da.figure = (ballExpr (RibbonDiagramB.coupon FreeMonoidalCategory.unit _ u)
      (RibbonDiagramB.id (wordRow [V, X, X']))).figure)
    (φ : RibbonDiagramB.obj (wordRow [V, Y, Y']) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.unit : FreeMonoidalCategory (C × Bool)))
    (hDb : Db.figure =
      (RibbonDiagramB.coupon (wordRow [V, Y, Y']) FreeMonoidalCategory.unit φ).figure)
    (f : RibbonDiagramB.obj (FreeMonoidalCategory.of (X', true)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (X, false)))
    (g : RibbonDiagramB.obj (FreeMonoidalCategory.of (Y, false)) ⟶
      RibbonDiagramB.obj (FreeMonoidalCategory.of (Y', true))) :
    Figure.image (𝓡 3) (pictureChart ∘ Φ.symm) (pulledPicture (Φ ∘ slabCoord) u f φ g) =
      hopfFigure holeMotion turnedMotion Da Db V
        ((RibbonDiagramB.coupon (FreeMonoidalCategory.of (X', true))
          (FreeMonoidalCategory.of (X, false)) f).comp
            (RibbonDiagramB.id (FreeMonoidalCategory.of (X, false))))
        ((RibbonDiagramB.id (FreeMonoidalCategory.of (Y, false))).comp
          (RibbonDiagramB.coupon (FreeMonoidalCategory.of (Y, false))
            (FreeMonoidalCategory.of (Y', true)) g)) :=
  image_pulledPicture_eq
    (fun k _ ht => (eventually_contMDiffAt_hopfChart_legPath k.2
      (lt_of_lt_of_le (by norm_num) ht.1)).self_of_nhds.mdifferentiableAt
      (by simp))
    (fun k _ ht =>
      (eventually_contMDiffAt_hopfCochart_colegPath k.2
        (lt_of_le_of_lt ht.2 (by norm_num))).self_of_nhds.mdifferentiableAt
        (by simp))
    (fun _ hx => ((Φ.contMDiff _).mdifferentiableAt (by simp)).comp _
      ((image_pictureChart_regular
        (legSupport_subset_image_pictureChart hx)).2.mdifferentiableAt (by simp)))
    (fun x hx => by
      have hq := (pictureChart_slabCoord_of_mem (legSupport_subset_image_pictureChart hx)).1
      refine ContMDiffAt.mdifferentiableAt ?_ (by simp : (∞ : WithTop ℕ∞) ≠ 0)
      refine ContMDiffAt.comp _ ?_ Φ.symm.contMDiff.contMDiffAt
      rw [Function.comp_apply, Φ.symm_apply_apply]
      exact contMDiffOn_pictureChart.contMDiffAt (isOpen_coneSlab.mem_nhds hq))
    (fun x hx => by
      filter_upwards [(image_pictureChart_regular
        (legSupport_subset_image_pictureChart hx)).1] with y hy
      simp only [Function.comp_apply, Φ.symm_apply_apply]
      exact (pictureChart_slabCoord_of_mem hy).2)
    (fun x hx => by
      simp only [Function.comp_apply, Φ.symm_apply_apply]
      exact pictureChart_slabCoord_couponSupport hx)
    u hDa φ hDb f g

end Picture

end BordismPresentation.ModularFunctor

end
