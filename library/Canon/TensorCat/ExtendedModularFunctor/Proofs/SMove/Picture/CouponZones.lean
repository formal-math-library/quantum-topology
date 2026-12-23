/-
The coordinates of the slab on the plane of the axes.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.Chart
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.CouponAxes
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.ExactZone

/-!
# The slab on the plane of the axes

A point whose turned picture coordinates lie in the plane of the page has the middle first
coordinate in the slab, its second one is the squashed slope of its direction.  Near either centre
the height is affine in the square of the distance, over the coupon of a column it is the
logarithm of the length, and the turn brings all these points back into the page.

## Main results

* `BordismPresentation.ModularFunctor.slabCoord_axis`, `slabCoord_swap_axis`.
* `BordismPresentation.ModularFunctor.slabCoord_holeAxis`, `slabCoord_swap_holeAxis`,
  `slabCoord_columnAxis`, `slabCoord_swap_columnAxis`.
* `BordismPresentation.ModularFunctor.chart_slabCoord_page`: off the ray `Y = Z > 0` the chart
  undoes the coordinates.
* `BordismPresentation.ModularFunctor.abs_slabShrink_lt`, `slabShrink_mem`.
-/

open Set RibbonGraphB Filter
open scoped ContDiff Real Topology Manifold
open Metric (sphere)
open DGGPR (sqRadius)
open DGGPR.Spanning (sqRadius_smul)

noncomputable section

namespace BordismPresentation.ModularFunctor

/-- The square of the length in the page of a point of the plane of the axes. -/
def axisSquare (p : ℝ × ℝ) : ℝ :=
  axisY p ^ 2 + axisZ p ^ 2

theorem pictureCoords_axis (a e : ℝ) :
    pictureCoords (solidPoint (a, 0, e)) = (0, axisY (a, e), axisZ (a, e)) := by
  obtain ⟨h1, h2, h3⟩ := solidPoint_axis_coords a e rfl
  rw [pictureCoords_eq, neg_div, h1, h2, h3]

theorem solidPoint_axis_fst_ne_one (a e : ℝ) : (solidPoint (a, 0, e)).1 0 ≠ 1 := by
  simp only [coe_solidPoint, PiLp.smul_apply, smul_eq_mul, solidDir, solidScale_axis]
  simp
  intro h
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [inv_mul_eq_div, div_eq_one_iff_eq hs.ne'] at h
  have := Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)
  rw [← h] at this
  linarith

theorem swap_axis_fst_ne_one {a e : ℝ} (h : 0 < axisSquare (a, e)) :
    (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e))).1 0 ≠ 1 := by
  simp only [Manifold.coe_sphereEquiv, swapTori_apply, coe_solidPoint, PiLp.smul_apply,
    smul_eq_mul, solidDir, solidScale_axis]
  simp [solidAngle]
  intro h1
  have hs : 0 < √(1 + a ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [inv_mul_eq_div, div_eq_one_iff_eq hs.ne'] at h1
  have h2 := Real.one_le_sqrt.2 (show 1 ≤ 1 + a ^ 2 by nlinarith)
  have h3 := Real.cos_le_one (2 * π * bandHeight e)
  have ha : a = 0 := by
    have := Real.sq_sqrt (show 0 ≤ 1 + a ^ 2 by positivity)
    rw [show √(1 + a ^ 2) = 1 by linarith] at this
    exact sq_eq_zero_iff.1 (by linarith)
  subst ha
  simp only [axisSquare, axisY, axisZ, axisFactor, axisAngle] at h
  simp at h h1
  nlinarith [Real.sin_sq_add_cos_sq (2 * π * bandHeight e)]

theorem pictureCoords_swap_axis {a e : ℝ} (h : 0 < axisSquare (a, e)) :
    pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e))) =
      (2 / axisSquare (a, e) * axisZ (a, e), 2 / axisSquare (a, e) * axisY (a, e), 0) := by
  obtain ⟨h1, h2, h3⟩ := swap_axis_coords a e (x :=
    (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e))).1) (Manifold.coe_sphereEquiv _ _) h
  rw [pictureCoords_eq, neg_div, h1, h2, h3]
  rfl

section Page

variable {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {Y Z c : ℝ}

theorem pictureLatitude_smul {s : ℝ} (hs : 0 < s) (v : ℝ × ℝ × ℝ) :
    pictureLatitude (s • v) = pictureLatitude v := by
  rw [pictureLatitude, pictureLatitude, sqRadius_smul, Real.sqrt_mul (sq_nonneg s),
    Real.sqrt_sq hs.le, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, mul_div_mul_left _ _ hs.ne']

theorem turnAboutSecond_smul (θ s : ℝ) (v : ℝ × ℝ × ℝ) :
    turnAboutSecond θ (s • v) = s • turnAboutSecond θ v := by
  simp only [turnAboutSecond, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk,
    Prod.mk.injEq]
  exact ⟨by ring, trivial, by ring⟩

/-- The turned point of a point whose turned coordinates are in the page. -/
theorem pictureTurn_pictureLift_page (hv : pictureCoords x ≠ 0) (hc : 0 < c)
    (h : turnAboutSecond (pictureAngle (pictureHeight (pictureCoords x))
      (pictureLatitude (pictureCoords x))) (pictureCoords x) = (0, c * Y, c * Z)) :
    ∃ s > (0 : ℝ), pictureTurn (pictureLift (pictureCoords x)) = (0, s * Y, s * Z) ∧
      logRadius (0, s * Y, s * Z) = pictureHeight (pictureCoords x) := by
  set v := pictureCoords x
  set s₀ := Real.exp (pictureHeight v) / √(sqRadius v)
  have hs : 0 < s₀ := div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (sqRadius_pos hv))
  have e : pictureTurn (pictureLift v) = (0, s₀ * c * Y, s₀ * c * Z) := by
    rw [pictureTurn, logRadius_pictureLift hv, pictureLift, pictureLatitude_smul hs,
      turnAboutSecond_smul, h]
    simp [mul_assoc, s₀]
  refine ⟨s₀ * c, mul_pos hs hc, e, ?_⟩
  rw [← e, ← logRadius_pictureLift hv, logRadius, logRadius, pictureTurn,
    sqRadius_turnAboutSecond]

/-- **The slab coordinates of such a point.** -/
theorem slabCoord_page (hv : pictureCoords x ≠ 0) (hc : 0 < c)
    (h : turnAboutSecond (pictureAngle (pictureHeight (pictureCoords x))
      (pictureLatitude (pictureCoords x))) (pictureCoords x) = (0, c * Y, c * Z)) :
    slabCoord x = (1 / 2, 1 / 2 + slabShrink (pageSlope Y Z),
      5 / 8 * (pictureHeight (pictureCoords x) + 1 / 4)) := by
  obtain ⟨s, hs, e, hL⟩ := pictureTurn_pictureLift_page hv hc h
  rw [slabCoord, e, pictureSlab, hL, ← pageSlope_smul hs Y Z, pageSlope]
  refine Prod.ext (by simp [slabShrink]) (Prod.ext ?_ rfl)
  simp only [sqRadius]
  rw [show (0 : ℝ) ^ 2 + (s * Y) ^ 2 + (s * Z) ^ 2 = (s * Y) ^ 2 + (s * Z) ^ 2 by ring]
  congr 2
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [div_div, mul_sub, mul_div_cancel₀ _ h2]

/-- Off the ray `Y = Z ≥ 0` the chart undoes the coordinates there, and they are smooth. -/
theorem chart_slabCoord_page (hx : x.1 0 ≠ 1) (hv : pictureCoords x ≠ 0) (hc : 0 < c)
    (h : turnAboutSecond (pictureAngle (pictureHeight (pictureCoords x))
      (pictureLatitude (pictureCoords x))) (pictureCoords x) = (0, c * Y, c * Z))
    (hray : Y < 0 ∨ Z < 0 ∨ Y ≠ Z) :
    pictureChart (slabCoord x) = x ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord x := by
  obtain ⟨s, hs, e, -⟩ := pictureTurn_pictureLift_page hv hc h
  have hN : ((pictureTurn (pictureLift (pictureCoords x))).2.1 +
      (pictureTurn (pictureLift (pictureCoords x))).2.2) / √2 ≠
        √(sqRadius (pictureTurn (pictureLift (pictureCoords x)))) := by
    rw [e, sqRadius]
    have e2 : √((0 : ℝ) ^ 2 + (s * Y) ^ 2 + (s * Z) ^ 2) = s * √(Y ^ 2 + Z ^ 2) := by
      rw [show (0 : ℝ) ^ 2 + (s * Y) ^ 2 + (s * Z) ^ 2 = s ^ 2 * (Y ^ 2 + Z ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
    simp only [e2]
    intro e3
    rw [div_eq_iff (Real.sqrt_pos.2 two_pos).ne'] at e3
    nlinarith [mul_pos hs (pageSlope_den_pos hray)]
  exact ⟨pictureChart_slabCoord hx hv hN, contMDiffAt_slabCoord hx hv hN⟩

end Page

section Axis

variable {a e : ℝ}

theorem axisPlane_ne_zero {Y Z : ℝ} (h : 0 < Y ^ 2 + Z ^ 2) :
    ((0, Y, Z) : ℝ × ℝ × ℝ) ≠ 0 ∧ ((Z, Y, 0) : ℝ × ℝ × ℝ) ≠ 0 := by
  constructor <;> intro e <;> simp [Prod.ext_iff] at e <;> simp [e] at h

theorem pictureLatitude_axisPlane (Y Z : ℝ) :
    pictureLatitude (0, Y, Z) = Y / √(Y ^ 2 + Z ^ 2) ∧
      pictureLatitude (Z, Y, 0) = Y / √(Y ^ 2 + Z ^ 2) := by
  constructor <;> rw [pictureLatitude, sqRadius] <;> ring_nf

theorem logRadius_axisPlane (Y Z : ℝ) :
    logRadius (0, Y, Z) = Real.log √(Y ^ 2 + Z ^ 2) ∧
      logRadius (Z, Y, 0) = Real.log √(Y ^ 2 + Z ^ 2) := by
  constructor <;> rw [logRadius, sqRadius, Real.log_sqrt (by positivity)] <;> ring_nf

theorem axisPlane_turn (p : ℝ × ℝ) :
    turnAboutSecond (π / 2) (2 / axisSquare p * axisZ p, 2 / axisSquare p * axisY p, 0) =
      (0, 2 / axisSquare p * axisY p, 2 / axisSquare p * axisZ p) := by
  simp [turnAboutSecond]

/-- The point of the plane of the axes seen in the first chart. -/
theorem slabCoord_axis (h : 0 < axisSquare (a, e)) {H : ℝ}
    (hH : pictureHeight (0, axisY (a, e), axisZ (a, e)) = H)
    (hΩ : pictureAngle H (axisY (a, e) / √(axisSquare (a, e))) = 0) :
    slabCoord (solidPoint (a, 0, e)) =
        (1 / 2, 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))),
          5 / 8 * (H + 1 / 4)) ∧
      ((axisY (a, e) < 0 ∨ axisZ (a, e) < 0 ∨ axisY (a, e) ≠ axisZ (a, e)) →
        pictureChart (slabCoord (solidPoint (a, 0, e))) = solidPoint (a, 0, e) ∧
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord (solidPoint (a, 0, e))) := by
  have hv := pictureCoords_axis a e
  have hne : pictureCoords (solidPoint (a, 0, e)) ≠ 0 := by
    rw [hv]; exact (axisPlane_ne_zero h).1
  have ht : turnAboutSecond (pictureAngle (pictureHeight (pictureCoords (solidPoint (a, 0, e))))
      (pictureLatitude (pictureCoords (solidPoint (a, 0, e))))) (pictureCoords (solidPoint
        (a, 0, e))) = (0, 1 * axisY (a, e), 1 * axisZ (a, e)) := by
    rw [hv, hH, (pictureLatitude_axisPlane _ _).1, ← axisSquare, hΩ, turnAboutSecond_zero,
      one_mul, one_mul]
  refine ⟨?_, chart_slabCoord_page (solidPoint_axis_fst_ne_one a e) hne one_pos ht⟩
  rw [slabCoord_page hne one_pos ht, hv, hH]

/-- The point of the plane of the axes seen in the second chart. -/
theorem slabCoord_swap_axis (h : 0 < axisSquare (a, e)) {H : ℝ}
    (hH : pictureHeight (2 / axisSquare (a, e) * axisZ (a, e),
      2 / axisSquare (a, e) * axisY (a, e), 0) = H)
    (hΩ : pictureAngle H (axisY (a, e) / √(axisSquare (a, e))) = π / 2) :
    slabCoord (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e))) =
        (1 / 2, 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))),
          5 / 8 * (H + 1 / 4)) ∧
      ((axisY (a, e) < 0 ∨ axisZ (a, e) < 0 ∨ axisY (a, e) ≠ axisZ (a, e)) →
        pictureChart (slabCoord (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e)))) =
            Manifold.sphereEquiv swapTori (solidPoint (a, 0, e)) ∧
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord
            (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e)))) := by
  have hc : 0 < 2 / axisSquare (a, e) := div_pos two_pos h
  set c := 2 / axisSquare (a, e)
  set x := Manifold.sphereEquiv swapTori (solidPoint (a, 0, e))
  have hv : pictureCoords x = (c * axisZ (a, e), c * axisY (a, e), 0) := pictureCoords_swap_axis h
  have hcv : ((c * axisZ (a, e), c * axisY (a, e), 0) : ℝ × ℝ × ℝ) =
      c • (axisZ (a, e), axisY (a, e), 0) := by simp
  have hne : pictureCoords x ≠ 0 := by
    rw [hv, hcv]; exact smul_ne_zero hc.ne' (axisPlane_ne_zero h).2
  have ht : turnAboutSecond (pictureAngle (pictureHeight (pictureCoords x))
      (pictureLatitude (pictureCoords x))) (pictureCoords x) =
        (0, c * axisY (a, e), c * axisZ (a, e)) := by
    rw [hv, hH, hcv, pictureLatitude_smul hc, (pictureLatitude_axisPlane _ _).2, ← axisSquare, hΩ,
      ← hcv]
    exact axisPlane_turn _
  refine ⟨?_, chart_slabCoord_page (swap_axis_fst_ne_one h) hne hc ht⟩
  rw [slabCoord_page hne hc ht, hv, hH]

theorem logRadius_flip_axis {p : ℝ × ℝ} (h : 0 < axisSquare p) :
    flipSpace (2 / axisSquare p * axisZ p, 2 / axisSquare p * axisY p, 0) =
      (0, axisY p, axisZ p) ∧
    logRadius (2 / axisSquare p * axisZ p, 2 / axisSquare p * axisY p, 0) =
      Real.log 2 - Real.log √(axisSquare p) := by
  have hN : sqRadius ((2 / axisSquare p * axisZ p, 2 / axisSquare p * axisY p, 0) : ℝ × ℝ × ℝ) =
      4 / axisSquare p := by
    rw [sqRadius, axisSquare] at *
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [flipSpace, hN]
    simp
    constructor <;> field_simp <;> ring
  · rw [logRadius, hN, Real.log_div four_ne_zero h.ne', Real.log_sqrt h.le,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    ring

end Axis

section Hole

/-- The slope on the place of the coupon of a ball. -/
def holeSlope (y t : ℝ) : ℝ :=
  pageSlope (axisY (holeAxis y t)) (axisZ (holeAxis y t))

theorem sqRadius_holeAxis_le (y : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (3 / 4)) :
    ((holeAxis y t).1, (0 : ℝ), (holeAxis y t).2) ≠ 0 ∧
      (holeAxis y t).1 ^ 2 + (0 : ℝ) ^ 2 + (holeAxis y t).2 ^ 2 ≤ (9 / 64) ^ 2 := by
  refine ⟨fun h => ?_, ?_⟩
  · simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h
    exact (holeAxis_ne y ht.1).elim (fun e => e h.1) fun e => e h.2.2
  · have h8 := pow_le_pow_left₀ (by linarith [ht.1] : 0 ≤ t / 8)
      (show t / 8 ≤ 9 / 64 by linarith [ht.2]) 2
    have h := sq_holeAxis y t
    linarith

theorem axisSquare_holeAxis_pos (y : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (3 / 4)) :
    0 < axisSquare (holeAxis y t) := by
  obtain ⟨h0, h1⟩ := sqRadius_holeAxis_le y ht
  have hv := (solidPoint_zone h0 h1).2.2.1
  refine (add_nonneg (sq_nonneg _) (sq_nonneg _)).lt_of_ne' fun e => hv ?_
  obtain ⟨e1, e2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).1 e
  rw [pictureCoords_axis]
  simp [sq_eq_zero_iff.1 e1, sq_eq_zero_iff.1 e2]

theorem pictureHeight_holeAxis (y : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (3 / 4)) :
    pictureHeight (0, axisY (holeAxis y t), axisZ (holeAxis y t)) =
      -(1 / 4) + (t / 8) ^ 2 / 20 := by
  obtain ⟨h0, h1⟩ := sqRadius_holeAxis_le y ht
  rw [← pictureCoords_axis, pictureHeight_solidPoint h0 h1, sqRadius, ← sq_holeAxis y t]
  ring

theorem pictureHeight_swap_holeAxis (y : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (3 / 4)) :
    pictureHeight (2 / axisSquare (holeAxis y t) * axisZ (holeAxis y t),
      2 / axisSquare (holeAxis y t) * axisY (holeAxis y t), 0) =
      27 / 20 - (t / 8) ^ 2 / 20 := by
  obtain ⟨h0, h1⟩ := sqRadius_holeAxis_le y ht
  have hn := axisSquare_holeAxis_pos y ht
  rw [← pictureCoords_swap_axis (a := (holeAxis y t).1) (e := (holeAxis y t).2) hn,
    pictureHeight_swapTori_solidPoint h0 h1, sqRadius, ← sq_holeAxis y t]
  ring

/-- **The coupon of the first ball in the slab.** -/
theorem slabCoord_holeAxis (y : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (3 / 4)) :
    slabCoord (solidPoint ((holeAxis y t).1, 0, (holeAxis y t).2)) =
        (1 / 2, 1 / 2 + slabShrink (holeSlope y t), (t / 8) ^ 2 / 32) ∧
      (y ≤ 3 / 4 → t ≤ 2 / 3 →
        pictureChart (slabCoord (solidPoint ((holeAxis y t).1, 0, (holeAxis y t).2))) =
            solidPoint ((holeAxis y t).1, 0, (holeAxis y t).2) ∧
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord
            (solidPoint ((holeAxis y t).1, 0, (holeAxis y t).2))) := by
  have hn := axisSquare_holeAxis_pos y ht
  have h8 : (t / 8) ^ 2 ≤ (3 / 32) ^ 2 :=
    pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2
  obtain ⟨h1, h2⟩ := slabCoord_axis (a := (holeAxis y t).1) (e := (holeAxis y t).2)
    hn (pictureHeight_holeAxis y ht)
    (pictureAngle_of_le (by linarith) _)
  refine ⟨h1.trans ?_, fun hy ht' => h2 (holeAxis_offRay hy ⟨ht.1, ht'⟩).1⟩
  rw [holeSlope, Prod.mk.eta]
  ring_nf

/-- **The coupon of the second ball in the slab.** -/
theorem slabCoord_swap_holeAxis (y : ℝ) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (3 / 4)) :
    slabCoord (Manifold.sphereEquiv swapTori
        (solidPoint ((holeAxis y t).1, 0, (holeAxis y t).2))) =
        (1 / 2, 1 / 2 + slabShrink (holeSlope y t), 1 - (t / 8) ^ 2 / 32) ∧
      (y ≤ 3 / 4 → t ≤ 2 / 3 →
        pictureChart (slabCoord (Manifold.sphereEquiv swapTori
            (solidPoint ((holeAxis y t).1, 0, (holeAxis y t).2)))) =
            Manifold.sphereEquiv swapTori (solidPoint ((holeAxis y t).1, 0, (holeAxis y t).2)) ∧
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord (Manifold.sphereEquiv swapTori
            (solidPoint ((holeAxis y t).1, 0, (holeAxis y t).2)))) := by
  have hn := axisSquare_holeAxis_pos y ht
  have h8 : (t / 8) ^ 2 ≤ (3 / 32) ^ 2 :=
    pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2
  obtain ⟨h1, h2⟩ := slabCoord_swap_axis (a := (holeAxis y t).1) (e := (holeAxis y t).2)
    hn (pictureHeight_swap_holeAxis y ht) (by
    rw [pictureAngle_of_ge (by linarith), topStep,
      smoothStep_of_ge (by norm_num) (by linarith)]
    ring)
  refine ⟨h1.trans ?_, fun hy ht' => h2 (holeAxis_offRay hy ⟨ht.1, ht'⟩).1⟩
  rw [holeSlope, Prod.mk.eta]
  ring_nf

end Hole

section Column

/-- The slope on the place of the coupon of a column. -/
def columnSlope (v u : ℝ) : ℝ :=
  pageSlope (axisY (columnAxis v u)) (axisZ (columnAxis v u))

/-- The logarithm of the length on the place of the coupon of a column. -/
def columnLog (v u : ℝ) : ℝ :=
  Real.log √(axisY (columnAxis v u) ^ 2 + axisZ (columnAxis v u) ^ 2)

theorem columnLog_mem {v u : ℝ} (hv : |v| ≤ 1 / 32) (hu : u ∈ Icc (3 / 4 : ℝ) 1) :
    columnLog v u ∈ Ioo (14 / 25 : ℝ) (18 / 25) := by
  obtain ⟨⟨h1, h2⟩, -⟩ := columnAxis_bounds hv hu
  have hE : Real.exp (28 / 25) < 7 / 2 := by
    rw [show (28 / 25 : ℝ) = 1 + 3 / 25 by norm_num, Real.exp_add]
    have h' : Real.exp (3 / 25) ≤ 25 / 22 := by
      have h := Real.add_one_le_exp (-(3 / 25 : ℝ))
      rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h
      norm_num at h ⊢
      linarith
    have := mul_le_mul Real.exp_one_lt_d9.le h' (Real.exp_pos _).le (by norm_num)
    linarith
  have hl := Real.log_lt_log (Real.exp_pos _) (hE.trans_le h1)
  rw [Real.log_exp] at hl
  have hu' : Real.log (axisY (columnAxis v u) ^ 2 + axisZ (columnAxis v u) ^ 2) ≤
      Real.log (2 ^ 2) + 1 / 20 := by
    rw [← sub_le_iff_le_add', ← Real.log_div (by linarith) (by norm_num)]
    refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by norm_num))).trans ?_
    linarith
  rw [Real.log_pow] at hu'
  push_cast at hu'
  rw [columnLog, Real.log_sqrt (by linarith)]
  constructor <;> linarith [Real.log_two_lt_d9]

theorem latitude_column_le {v u : ℝ} (hv : |v| ≤ 1 / 32) (hu : u ∈ Icc (3 / 4 : ℝ) 1) :
    0 < axisSquare (columnAxis v u) ∧
      axisY (columnAxis v u) / √(axisSquare (columnAxis v u)) ≤ -(9 / 10) := by
  obtain ⟨⟨h1, h2⟩, hY, -⟩ := columnAxis_bounds hv hu
  have hn : 0 < axisSquare (columnAxis v u) := by rw [axisSquare]; linarith
  refine ⟨hn, ?_⟩
  rw [div_le_iff₀ (Real.sqrt_pos.2 hn), axisSquare]
  have : √(axisY (columnAxis v u) ^ 2 + axisZ (columnAxis v u) ^ 2) ≤ 21 / 10 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  linarith

theorem switches_of_le {a : ℝ} (ha : a ≤ -(9 / 10)) :
    crossingSwitch a = 1 ∧ frontSwitch a = 0 := by
  have : 1 / √2 ≤ 3 / 4 := by
    rw [div_le_iff₀ (Real.sqrt_pos.2 two_pos)]
    linarith [Real.le_sqrt_of_sq_le (show (4 / 3 : ℝ) ^ 2 ≤ 2 by norm_num)]
  refine ⟨?_, smoothStep_of_le (by norm_num) (by linarith)⟩
  rw [crossingSwitch, smoothStep_of_le (by linarith) (by linarith), sub_zero]

/-- **The coupon of the first column in the slab.** -/
theorem slabCoord_columnAxis {v u : ℝ} (hv : |v| ≤ 1 / 32) (hu : u ∈ Icc (3 / 4 : ℝ) 1) :
    slabCoord (solidPoint ((columnAxis v u).1, 0, (columnAxis v u).2)) =
        (1 / 2, 1 / 2 + slabShrink (columnSlope v u), 5 / 8 * (columnLog v u + 1 / 4)) ∧
      pictureChart (slabCoord (solidPoint ((columnAxis v u).1, 0, (columnAxis v u).2))) =
          solidPoint ((columnAxis v u).1, 0, (columnAxis v u).2) ∧
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord
          (solidPoint ((columnAxis v u).1, 0, (columnAxis v u).2)) := by
  obtain ⟨hn, hlat⟩ := latitude_column_le hv hu
  obtain ⟨-, hY, -⟩ := columnAxis_bounds hv hu
  obtain ⟨l1, l2⟩ := columnLog_mem hv hu
  obtain ⟨c1, c2⟩ := crossingHeight_bounds
  have hH : pictureHeight (0, axisY (columnAxis v u), axisZ (columnAxis v u)) = columnLog v u := by
    have hL := (logRadius_axisPlane (axisY (columnAxis v u)) (axisZ (columnAxis v u))).1
    rw [← columnLog] at hL
    rw [pictureHeight_eq_heightBase ⟨by linarith [log_marks.2.1, Real.log_two_gt_d9],
      by linarith [Real.log_two_gt_d9]⟩, hL, heightBase_of_mem ⟨by linarith, by linarith⟩]
  obtain ⟨h1, h2⟩ := slabCoord_axis (a := (columnAxis v u).1) (e := (columnAxis v u).2) hn hH (by
    rw [pictureAngle_of_mem_high ⟨by linarith, by linarith⟩, (switches_of_le hlat).1,
      (switches_of_le hlat).2]
    ring)
  exact ⟨h1, h2 (Or.inl (lt_of_le_of_lt hY (by norm_num)))⟩

/-- **The coupon of the second column in the slab.** -/
theorem slabCoord_swap_columnAxis {v u : ℝ} (hv : |v| ≤ 1 / 32) (hu : u ∈ Icc (3 / 4 : ℝ) 1) :
    slabCoord (Manifold.sphereEquiv swapTori
        (solidPoint ((columnAxis v u).1, 0, (columnAxis v u).2))) =
        (1 / 2, 1 / 2 + slabShrink (columnSlope v u),
          5 / 8 * (Real.log 2 - columnLog v u + 1 / 4)) ∧
      pictureChart (slabCoord (Manifold.sphereEquiv swapTori
          (solidPoint ((columnAxis v u).1, 0, (columnAxis v u).2)))) =
          Manifold.sphereEquiv swapTori (solidPoint ((columnAxis v u).1, 0, (columnAxis v u).2)) ∧
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ slabCoord (Manifold.sphereEquiv swapTori
          (solidPoint ((columnAxis v u).1, 0, (columnAxis v u).2))) := by
  obtain ⟨hn, hlat⟩ := latitude_column_le hv hu
  obtain ⟨-, hY, -⟩ := columnAxis_bounds hv hu
  obtain ⟨l1, l2⟩ := columnLog_mem hv hu
  obtain ⟨c1, c2⟩ := crossingHeight_bounds
  have hH : pictureHeight (2 / axisSquare (columnAxis v u) * axisZ (columnAxis v u),
      2 / axisSquare (columnAxis v u) * axisY (columnAxis v u), 0) =
        Real.log 2 - columnLog v u := by
    have hL := (logRadius_flip_axis hn).2
    rw [axisSquare, ← columnLog, ← axisSquare] at hL
    rw [pictureHeight_eq_heightBase ⟨by linarith [log_marks.2.1, Real.log_two_gt_d9],
      by linarith [Real.log_two_gt_d9]⟩, hL,
      heightBase_of_mem ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩]
  obtain ⟨h1, h2⟩ := slabCoord_swap_axis (a := (columnAxis v u).1) (e := (columnAxis v u).2)
    hn hH (by
    rw [pictureAngle_of_mem_low ⟨by linarith [Real.log_two_gt_d9],
      by linarith [Real.log_two_lt_d9]⟩, (switches_of_le hlat).1]
    ring)
  exact ⟨h1, h2 (Or.inl (lt_of_le_of_lt hY (by norm_num)))⟩

end Column

section Squash

theorem strictMono_slabShrink : StrictMono slabShrink := fun _ _ h =>
  div_lt_div_of_pos_right (Real.arsinh_strictMono (by linarith))
    (mul_pos four_pos (Real.arsinh_pos_iff.2 (by norm_num)))

theorem hasDerivAt_slabShrink (r : ℝ) : ∃ c > (0 : ℝ), HasDerivAt slabShrink c r := by
  have h0 : 0 < Real.arsinh 10 := Real.arsinh_pos_iff.2 (by norm_num)
  refine ⟨(√(1 + (10 * r) ^ 2))⁻¹ * 10 / (4 * Real.arsinh 10), by positivity, ?_⟩
  show HasDerivAt (fun r => Real.arsinh (10 * r) / (4 * Real.arsinh 10)) _ r
  refine ((((hasDerivAt_id' r).const_mul (10 : ℝ)).arsinh).div_const _).congr_deriv ?_
  simp

/-- A slope at most `4` stays inside the square. -/
theorem abs_slabShrink_lt {r : ℝ} (hr : |r| ≤ 4) : |slabShrink r| < 1 / 2 := by
  have h0 : 0 < Real.arsinh 10 := Real.arsinh_pos_iff.2 (by norm_num)
  have h4 : slabShrink 4 < 1 / 2 := by
    rw [slabShrink, div_lt_iff₀ (by positivity), ← Real.sinh_lt_sinh, Real.sinh_arsinh,
      show 1 / 2 * (4 * Real.arsinh 10) = 2 * Real.arsinh 10 by ring, Real.sinh_two_mul,
      Real.sinh_arsinh, Real.cosh_arsinh]
    nlinarith [Real.le_sqrt_of_sq_le (show (3 : ℝ) ^ 2 ≤ 1 + 10 ^ 2 by norm_num)]
  have hneg : slabShrink (-4) = -slabShrink 4 := by
    rw [slabShrink, slabShrink, mul_neg, Real.arsinh_neg, neg_div]
  obtain ⟨h1, h2⟩ := abs_le.1 hr
  rw [abs_lt]
  constructor <;> linarith [strictMono_slabShrink.monotone h1, strictMono_slabShrink.monotone h2]

/-- Slopes in `(0, 1)` are in the quarter right of the middle. -/
theorem slabShrink_mem {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    slabShrink r ∈ Ioo (0 : ℝ) (1 / 4) := by
  have h0 : 0 < Real.arsinh 10 := Real.arsinh_pos_iff.2 (by norm_num)
  have e0 : slabShrink 0 = 0 := by simp [slabShrink]
  have e1 : slabShrink 1 = 1 / 4 := by
    rw [slabShrink, mul_one]
    field_simp
  rw [← e0, ← e1]
  exact ⟨strictMono_slabShrink hr.1, strictMono_slabShrink hr.2⟩

theorem abs_holeSlope_le {y t : ℝ} (hy : y ≤ 3 / 4) (ht : t ∈ Ioc (0 : ℝ) (2 / 3)) :
    |holeSlope y t| ≤ 4 := by
  obtain ⟨hray, hquad⟩ := holeAxis_offRay hy ht
  have hD := pageSlope_den_pos hray
  rw [holeSlope, pageSlope]
  set Y := axisY (holeAxis y t)
  set Z := axisZ (holeAxis y t)
  set n := √(Y ^ 2 + Z ^ 2)
  have hn : |Y| ≤ n ∧ |Z| ≤ n := by
    constructor <;> rw [← Real.sqrt_sq_eq_abs] <;>
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg Y, sq_nonneg Z])
  have h2 : 7 / 5 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨⟨y1, y2⟩, z1, z2⟩ := And.intro (abs_le.1 hn.1) (abs_le.1 hn.2)
  rw [abs_div, abs_of_pos hD, div_le_iff₀ hD, abs_le]
  have h3 : 7 / 5 * n ≤ √2 * n := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  rcases hquad with h | h <;> constructor <;> nlinarith

theorem columnSlope_mem {v u : ℝ} (hv : |v| ≤ 1 / 32) (hu : u ∈ Icc (3 / 4 : ℝ) 1) :
    columnSlope v u ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨⟨h1, h2⟩, hY, hs, -⟩ := columnAxis_bounds hv hu
  have hZ : 0 ≤ axisZ (columnAxis v u) := mul_nonneg (axisFactor_pos _).le hs
  rw [columnSlope, pageSlope]
  set Y := axisY (columnAxis v u)
  set Z := axisZ (columnAxis v u)
  have hn : 19 / 10 ≤ √(Y ^ 2 + Z ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hZ' : Z ≤ 4 / 5 := by nlinarith
  have h2' : 7 / 5 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hp := mul_le_mul h2' hn (by norm_num) (Real.sqrt_nonneg _)
  have hden : 0 < √2 * √(Y ^ 2 + Z ^ 2) - (Y + Z) := by linarith
  exact ⟨div_pos (by linarith) hden, (div_lt_one hden).2 (by linarith)⟩

end Squash

end BordismPresentation.ModularFunctor

end
