/-
The legs of the first ball from the coupon to the cut below the crossings.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegDirections
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegsRegular
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.PlanePoints
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.SlabLegs

/-!
# The legs of the first ball below the crossings

Up to the height `1 / 4` of the slab the legs of the first ball are in the plane of the axes and
are not turned: near the centre on the cone, further on along the axes or the radius of the
equator within the squared distance `5 / 3`.  So their slopes in the page give their places, they
rise, and their framings leave the page to the front.

## Main results

* `BordismPresentation.ModularFunctor.slabLeg_height_small`, `exists_hasDerivAt_height_leg`.
* `BordismPresentation.ModularFunctor.exists_leg_crossing`.
* `BordismPresentation.ModularFunctor.exists_leg_point`.
* `BordismPresentation.ModularFunctor.slabLeg_eq`, `slabLegFraming_fst_pos`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter RibbonGraphB
open Metric (sphere)
open DGGPR (sqRadius)

noncomputable section

namespace BordismPresentation.ModularFunctor

theorem legShare_mem (t : ℝ) :
    1 - smoothStep (1 / 3) (2 / 3) (24 * t - 14) ∈ Icc (0 : ℝ) 1 ∧
      (33 / 32 < t → 1 - smoothStep (1 / 3) (2 / 3) (24 * t - 14) = 0) := by
  refine ⟨⟨sub_nonneg.2 (smoothStep_le_one _ _ _), sub_le_self _ (smoothStep_nonneg _ _ _)⟩,
    fun h => ?_⟩
  rw [smoothStep_of_ge (by norm_num) (by linarith), sub_self]

/-- **The legs of the first ball on the cone.** -/
theorem exists_leg_cone {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (9 / 8)) :
    ∃ a e : Fin 3 → ℝ,
      (∀ k : Fin 3, hopfSpace holeMotion (legPath k t) = (a k, 0, e k) ∧
        a k ^ 2 + e k ^ 2 = (t / 8) ^ 2 ∧ a k ^ 2 + e k ^ 2 ≤ (9 / 64) ^ 2 ∧
        (e k ≤ 0 ∨ a k ≤ e k / 6)) ∧
      StrictMono fun k => pageSlope (axisY (a k, e k)) (axisZ (a k, e k)) := by
  obtain ⟨hμ, hμ0⟩ := legShare_mem t
  obtain ⟨a, e, h, hm⟩ := exists_hopfSpace_cone isSupportedFamily_holeMotion
    isBandPath_holeMotion hμ hμ0 ht
  refine ⟨a, e, fun k => ⟨(h k).1, (h k).2.1, ?_, (h k).2.2⟩, hm⟩
  rw [(h k).2.1]
  exact pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2

theorem hopfLeg_eq_solidPoint {k : ℕ} {t a e : ℝ}
    (h : hopfSpace holeMotion (legPath k t) = (a, 0, e)) : hopfLeg k t = solidPoint (a, 0, e) := by
  rw [hopfLeg, hopfChart, h]

/-- **Near the centre of the first ball the height is the square of the parameter.** -/
theorem slabLeg_height_small (k : Fin 3) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (9 / 8)) :
    (slabLeg k t).2.2 = (t / 8) ^ 2 / 32 ∧ sphereLog (hopfLeg k t) ≤ Real.log (9 / 25) := by
  obtain ⟨a, e, h, -⟩ := exists_leg_cone ht
  obtain ⟨hp, h1, h2, -⟩ := h k
  obtain ⟨h0, hq, -⟩ := cone_facts ht.1 h1 h2
  refine ⟨?_, ?_⟩
  · rw [slabLeg, slabCoord_height, hopfLeg_eq_solidPoint hp, pictureHeight_solidPoint h0 hq]
    simp only [sqRadius]
    linear_combination (1 / 32 : ℝ) * h1
  · rw [hopfLeg_eq_solidPoint hp]
    exact (solidPoint_zone h0 hq).2.2.2

theorem fin_three_cases (k : Fin 3) : k = 0 ∨ ((k : ℕ) = 1 ∨ (k : ℕ) = 2) := by
  fin_cases k <;> simp

/-- Within the logarithm `1 / 5` the squared distance is at most `5 / 3`. -/
theorem square_le_of_log_le {S : ℝ} (hS : 0 < S) (h : Real.log S ≤ 2 / 5) : S ≤ 5 / 3 := by
  have h1 := Real.add_one_le_exp (-(2 / 5 : ℝ))
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
  refine le_trans ?_ (h1.trans_eq (by norm_num))
  exact (Real.log_le_iff_le_exp hS).1 h

/-- Beyond the cone the logarithm grows. -/
theorem exists_hasDerivAt_log_leg (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (17 / 16 : ℝ) 2) :
    ∃ l > 0, HasDerivAt (fun s => sphereLog (hopfLeg k s)) l t := by
  rcases fin_three_cases k with rfl | hk
  · exact exists_hasDerivAt_logRadius_hopfLeg_zero ⟨ht.1, ht.2.le⟩
  · exact exists_hasDerivAt_logRadius_hopfLeg hk ht

/-- **The height of a leg of the first ball rises.** -/
theorem exists_hasDerivAt_height_leg (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2)
    (hL : 9 / 8 < t → sphereLog (hopfLeg k t) ≤ 1 / 5) :
    ∃ d > 0, HasDerivAt (fun s => (slabLeg k s).2.2) d t := by
  rcases lt_or_ge t (9 / 8) with h | h
  · refine ⟨t / 1024, by linarith [ht.1], ?_⟩
    have h1 : HasDerivAt (fun s : ℝ => (s / 8) ^ 2 / 32) (t / 1024) t :=
      (((hasDerivAt_id t).div_const 8).pow 2 |>.div_const 32).congr_deriv (by simp; ring)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 h] with s hs
    exact (slabLeg_height_small k ⟨hs.1, hs.2.le⟩).1
  have hl : sphereLog (hopfLeg k t) ≤ 1 / 5 := by
    rcases h.eq_or_lt with rfl | h'
    · linarith [(slabLeg_height_small k ⟨ht.1, le_rfl⟩).2,
        Real.log_neg (by norm_num : (0 : ℝ) < 9 / 25) (by norm_num)]
    · exact hL h'
  obtain ⟨l, hl0, hlog⟩ := exists_hasDerivAt_log_leg k (t := t) ⟨by linarith, ht.2⟩
  have hgauge : ∃ b > 0, HasDerivAt (fun s => spaceGauge (pictureCoords (hopfLeg k s))) b t := by
    rcases fin_three_cases k with rfl | hk
    · obtain ⟨d, hd, hE⟩ := exists_hasDerivAt_equatorRadius (τ := t - 1)
        ⟨by linarith, by linarith [ht.2]⟩
      obtain ⟨b, hb, hsq⟩ := exists_hasDerivAt_sq (hE.comp_sub_const t 1)
        (mul_pos (equatorRadius_pos (by linarith)) hd)
      refine ⟨b, hb, hsq.congr_of_eventuallyEq ?_⟩
      filter_upwards [Ioi_mem_nhds (show (17 / 16 : ℝ) < t by linarith)] with s hs
      rw [Fin.val_zero, hopfLeg_equator (le_of_lt hs), spaceGauge_axis (by simp [bandHeight])]
      ring
    · obtain ⟨hR, hR', -⟩ := axisRadius_mem (τ := t - 1) ⟨by linarith, by linarith [ht.2]⟩
      have hσ := axisSide_cases (k : ℕ)
      set σ := axisSide (k : ℕ)
      have hS : axisSquare (0, σ * axisRadius (t - 1)) ≤ 5 / 3 := by
        refine square_le_of_log_le (axisSquare_side hσ hR hR') ?_
        rw [hopfLeg_axis hk (by linarith), sphereLog_plane] at hl
        linarith
      have hd := hasDerivAt_axisRadius_shift (show 1 ≤ t by linarith)
      obtain ⟨b, hb, hsq⟩ := exists_hasDerivAt_sq hd
        (mul_pos hR (deriv_axisRadius_pos (by linarith)))
      refine ⟨b, hb, hsq.congr_of_eventuallyEq ?_⟩
      have hc : ContinuousAt (fun s => |bandHeight (σ * axisRadius (s - 1))|) t := by
        have := hd.continuousAt
        simp only [bandHeight]
        fun_prop
      filter_upwards [Ioi_mem_nhds (show (17 / 16 : ℝ) < t by linarith),
        hc.eventually_mem (Iio_mem_nhds (axis_side_bounds hσ hR hR' hS).2.2.1)] with s hs hs'
      rw [hopfLeg_axis hk (le_of_lt hs), spaceGauge_axis hs']
      rcases hσ with e | e <;> simp only [σ] at e ⊢ <;> rw [e] <;> ring
  obtain ⟨d, hd, hH⟩ := exists_hasDerivAt_pictureHeight
    (c := fun s => pictureCoords (hopfLeg k s)) hl0 hlog (fun _ => hgauge)
    (fun h' => by
      simp only [sphereLog] at hl
      linarith [log_marks.2.1, Real.log_two_gt_d9])
  exact ⟨5 / 8 * d, by positivity, ((hH.add_const (1 / 4)).const_mul (5 / 8 : ℝ))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun s => slabCoord_height _)⟩

/-- **Where the legs of the first ball reach the upper cut.** -/
theorem exists_leg_crossing (k : Fin 3) : ∃ b c : ℝ, 9 / 8 < b ∧ b < c ∧ c < 11 / 6 ∧
    (slabLeg k b).2.2 = 1 / 4 ∧ ∀ t ∈ Ioc (9 / 8 : ℝ) c, sphereLog (hopfLeg k t) ≤ 1 / 5 := by
  set L := fun s => sphereLog (hopfLeg k s) with hLd
  have hd : ∀ t ∈ Icc (9 / 8 : ℝ) (11 / 6), ∃ l > 0, HasDerivAt L l t := fun t ht =>
    exists_hasDerivAt_log_leg k ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : ContinuousOn L (Icc (9 / 8) (11 / 6)) := fun t ht => by
    obtain ⟨l, -, h⟩ := hd t ht
    exact h.continuousAt.continuousWithinAt
  have hm : StrictMonoOn L (Icc (9 / 8) (11 / 6)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc fun t ht => by
      obtain ⟨l, hl, h⟩ := hd t (interior_subset ht)
      rwa [h.deriv]
  have hlo : L (9 / 8) < 0 :=
    ((slabLeg_height_small k ⟨by norm_num, le_rfl⟩).2).trans_lt
      (Real.log_neg (by norm_num) (by norm_num))
  have hhi : 1 / 5 < L (11 / 6) := by
    simp only [hLd]
    have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 19 / 10 by norm_num)
    rcases fin_three_cases k with rfl | hk
    · rw [Fin.val_zero, hopfLeg_equator (by norm_num), sphereLog_plane,
        show (11 / 6 - 1 : ℝ) = 5 / 6 by norm_num]
      linarith [Real.log_le_log (by norm_num) axisSquare_near_face.1]
    · rw [hopfLeg_axis hk (by norm_num), sphereLog_plane,
        show (11 / 6 - 1 : ℝ) = 5 / 6 by norm_num]
      linarith [Real.log_le_log (by norm_num) (axisSquare_near_face.2 _ (axisSide_cases k))]
  obtain ⟨c, hc', hLc⟩ := intermediate_value_Ioo (by norm_num) hc
    (show (1 / 5 : ℝ) ∈ Ioo (L (9 / 8)) (L (11 / 6)) from ⟨by linarith, hhi⟩)
  obtain ⟨b, hb, hLb⟩ := intermediate_value_Ioo hc'.1.le
    (hc.mono (Icc_subset_Icc le_rfl hc'.2.le))
    (show (3 / 20 : ℝ) ∈ Ioo (L (9 / 8)) (L c) from ⟨by linarith, by rw [hLc]; norm_num⟩)
  refine ⟨b, c, hb.1, hb.2, hc'.2, ?_, fun t ht => ?_⟩
  · rw [slabLeg, slabCoord_height, pictureHeight_middle
      (w := pictureCoords (hopfLeg k b)) (by
        change L b ∈ _
        rw [hLb]
        norm_num)]
    change 5 / 8 * (L b + 1 / 4) = 1 / 4
    rw [hLb]
    norm_num
  · exact (hm.monotoneOn ⟨ht.1.le, ht.2.trans hc'.2.le⟩ ⟨hc'.1.le, hc'.2.le⟩ ht.2).trans hLc.le

/-- Below the crossings nothing is turned off the back. -/
theorem pictureAngle_eq_zero {h a : ℝ} (hh : h ≤ crossingHeight - 1 / 10)
    (ha : h < -(17 / 250) ∨ -(1 / √2) + 1 / 25 < a) : pictureAngle h a = 0 := by
  rcases ha with ha | ha
  · exact pictureAngle_of_le ha.le a
  · rw [pictureAngle, crossingStep, smoothStep_of_le (by linarith) hh,
      crossingSwitch_of_ge ha.le]
    ring

/-- **A leg of the first ball below the crossings**: in the plane of the axes, off the pole of the
page and not turned; beyond the cone in its window. -/
theorem exists_leg_point (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 2)
    (hL : 9 / 8 < t → sphereLog (hopfLeg k t) ≤ 1 / 5) :
    ∃ a e : ℝ, hopfSpace holeMotion (legPath k t) = (a, 0, e) ∧ 0 < axisSquare (a, e) ∧
      axisY (a, e) + axisZ (a, e) ≤ 9 / 10 * (√2 * √(axisY (a, e) ^ 2 + axisZ (a, e) ^ 2)) ∧
      pictureHeight (0, axisY (a, e), axisZ (a, e)) ≤ 1 / 5 ∧
      (pictureHeight (0, axisY (a, e), axisZ (a, e)) < -(17 / 250) ∨
        -(1 / √2) + 1 / 25 < axisY (a, e) / √(axisSquare (a, e))) ∧
      (9 / 8 < t →
        (k = 0 → 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))) < 1 / 4) ∧
        (k = 1 → 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))) ∈
          Ioo (1 / 4 : ℝ) (1 / 2)) ∧
        (k = 2 → 3 / 4 < 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))))) := by
  rcases le_or_gt t (9 / 8) with h | h
  · obtain ⟨a, e, hc, -⟩ := exists_leg_cone ⟨ht.1, h⟩
    obtain ⟨hp, h1, h2, h3⟩ := hc k
    obtain ⟨h0, hq, hS, -⟩ := cone_facts ht.1 h1 h2
    have hH := pictureHeight_solidPoint h0 hq
    rw [pictureCoords_axis] at hH
    have hs : sqRadius ((a k, 0, e k) : ℝ × ℝ × ℝ) ≤ (9 / 64) ^ 2 := hq
    exact ⟨a k, e k, hp, hS, axis_offRay_of_small h2 h3, by linarith, Or.inl (by linarith),
      fun h' => absurd h (not_le.2 h')⟩
  have hl := hL h
  have hlow : ∀ a e : ℝ, 0 < axisSquare (a, e) → hopfLeg k t = solidPoint (a, 0, e) →
      pictureHeight (0, axisY (a, e), axisZ (a, e)) ≤ 1 / 5 := by
    intro a e hS he
    rw [he, sphereLog, pictureCoords_axis] at hl
    rcases le_total (logRadius (0, axisY (a, e), axisZ (a, e))) (-(7 / 100)) with h' | h'
    · linarith [pictureHeight_le_of_logRadius_le (axisPlane_ne_zero hS).1 h']
    · rw [pictureHeight_middle ⟨h', by linarith⟩]
      exact hl
  have hinv := invSqrtTwo_mem.1
  rcases fin_three_cases k with rfl | hk
  · have he : hopfSpace holeMotion (legPath 0 t) = (equatorRadius (t - 1), 0, 0) := by
      rw [legPath_of_ge 0 (by linarith),
        hopfSpace_equator holeMotion_one_centre (by linarith)]
    have hR := equatorRadius_pos (τ := t - 1) (by linarith)
    obtain ⟨hw, hoff, hlat⟩ := equator_window hR
    exact ⟨_, 0, he, axisSquare_equator hR, hoff,
      hlow _ 0 (axisSquare_equator hR) (hopfLeg_eq_solidPoint he),
      Or.inr (by rw [hlat]; linarith),
      fun _ => ⟨fun _ => hw, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · obtain ⟨hR, hR', -⟩ := axisRadius_mem (τ := t - 1) ⟨by linarith, by linarith [ht.2]⟩
    have he : hopfSpace holeMotion (legPath k t) =
        (0, 0, axisSide k * axisRadius (t - 1)) := by
      rw [legPath_of_ge k (by linarith),
        hopfSpace_side isSupportedFamily_holeMotion hk (by linarith)]
    have hσ := axisSide_cases (k : ℕ)
    have hS : axisSquare (0, axisSide k * axisRadius (t - 1)) ≤ 5 / 3 := by
      refine square_le_of_log_le (axisSquare_side hσ hR hR') ?_
      rw [hopfLeg_eq_solidPoint he, sphereLog_plane] at hl
      linarith
    obtain ⟨hS0, hθ, -, hlat, hoff⟩ := axis_side_bounds hσ hR hR' hS
    refine ⟨0, _, he, hS0, hoff, hlow _ _ hS0 (hopfLeg_eq_solidPoint he),
      Or.inr (by linarith), fun _ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · subst h
      simp at hk
    · subst h
      have e1 : axisSide ((1 : Fin 3) : ℕ) * axisRadius (t - 1) = -axisRadius (t - 1) := by
        simp [axisSide]
      rw [e1] at hθ ⊢
      exact (axis_side_window hR).1 hθ
    · subst h
      have e2 : axisSide ((2 : Fin 3) : ℕ) * axisRadius (t - 1) = axisRadius (t - 1) := by
        simp [axisSide]
      rw [e2] at hθ ⊢
      exact (axis_side_window hR).2 hθ

/-- The place of such a leg in the slab is that of its slope. -/
theorem slabLeg_eq (k : Fin 3) {t a e : ℝ} (he : hopfSpace holeMotion (legPath k t) = (a, 0, e))
    (hS : 0 < axisSquare (a, e))
    (hH : pictureHeight (0, axisY (a, e), axisZ (a, e)) ≤ 1 / 5)
    (hlat : pictureHeight (0, axisY (a, e), axisZ (a, e)) < -(17 / 250) ∨
      -(1 / √2) + 1 / 25 < axisY (a, e) / √(axisSquare (a, e))) :
    slabLeg k t = (1 / 2, 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))),
        5 / 8 * (pictureHeight (0, axisY (a, e), axisZ (a, e)) + 1 / 4)) := by
  rw [slabLeg, hopfLeg_eq_solidPoint he]
  exact (slabCoord_axis hS rfl
    (pictureAngle_eq_zero (by linarith [crossingHeight_bounds.1]) hlat)).1

/-- Across the page the legs of the first ball move against the second axis of the cylinder. -/
theorem exists_hasDerivAt_hopfSpace_leg (k : Fin 3) {t : ℝ} (ht : 0 < t) :
    ∃ v, HasDerivAt (fun x => hopfSpace holeMotion (x, (legPath k t).2.1, t)) v (1 / 2) ∧
      v.2.1 < 0 := by
  rcases lt_or_ge t (33 / 32) with h | h
  · obtain ⟨c, hc, hv⟩ := hasDerivAt_hopfSpace_cone isSupportedFamily_holeMotion
      (legPath k t).2.1 ht h
    exact ⟨_, hv, neg_neg_of_pos hc⟩
  rw [show (legPath k t).2.1 = holePlace k by rw [legPath_of_ge k (by linarith)]]
  rcases fin_three_cases k with rfl | hk
  · rcases le_or_gt t (9 / 8) with h' | h'
    · obtain ⟨e, he, hv⟩ := hasDerivAt_hopfSpace_ray_first isSupportedFamily_holeMotion ht h'
      obtain ⟨c, hc, hI⟩ := fderiv_holeMotion_centre_I (smoothStep (1 / 32) (1 / 16) (t - 1))
      refine ⟨_, hv, ?_⟩
      rw [hI, fderiv_bandDir_real (holeMotion_centre_im _)]
      simp only [Prod.smul_snd, Prod.smul_fst, smul_eq_mul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero]
      refine mul_neg_of_pos_of_neg he (div_neg_of_neg_of_pos ?_ (Real.cosh_pos _))
      nlinarith [Real.pi_pos]
    · obtain ⟨v, hv, α, hα, -, -, hv2, -⟩ := hasDerivAt_hopfSpace_equator
        isSupportedFamily_holeMotion holeMotion_one_centre (show 17 / 16 ≤ t by linarith)
      refine ⟨v, hv, ?_⟩
      rw [hv2]
      exact neg_neg_of_pos (mul_pos hα (im_fderiv_holeMotion_centre_I_pos 1))
  · rcases le_or_gt t (9 / 8) with h' | h'
    · obtain ⟨c, hc, hv⟩ := hasDerivAt_hopfSpace_ray isSupportedFamily_holeMotion hk ht h'
      exact ⟨_, hv, neg_neg_of_pos hc⟩
    · exact hasDerivAt_hopfSpace_axis isSupportedFamily_holeMotion hk (by linarith)

/-- Across the page the first coordinate in space is against the second of the cylinder. -/
theorem exists_hasDerivAt_pictureCoords_solidPoint {q : ℝ → ℝ × ℝ × ℝ} {v : ℝ × ℝ × ℝ}
    {x a e : ℝ} (hq : HasDerivAt q v x) (h : q x = (a, 0, e)) :
    ∃ w, HasDerivAt (fun s => pictureCoords (solidPoint (q s))) w x ∧
      w.1 = -(v.2.1 * axisFactor a) := by
  obtain ⟨ha, hb, he⟩ := TangleB.hasDerivAt_coords hq
  have hD : √(1 + a ^ 2) - a ≠ 0 := by
    rw [sqrt_sub_eq_inv_axisFactor]
    exact inv_ne_zero (axisFactor_pos a).ne'
  have hS := ((((ha.fun_pow 2).const_add 1).fun_add (hb.fun_pow 2)).sqrt
    (by simp only [h]; positivity)).fun_sub ha
  have hS0 : √(1 + (q x).1 ^ 2 + (q x).2.1 ^ 2) - (q x).1 ≠ 0 := by simpa [h] using hD
  have hθ := hasDerivAt_axisAngle he
  refine ⟨_, ((hb.fun_div hS hS0).fun_neg.prodMk (((hθ.cos.fun_div hS hS0).sub_const 1).prodMk
    (hθ.sin.fun_div hS hS0))).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_), ?_⟩
  · have hp : 0 < √(1 + (q s).1 ^ 2 + (q s).2.1 ^ 2) := Real.sqrt_pos.2 (by positivity)
    simp only [pictureCoords_eq, coe_solidPoint, PiLp.smul_apply, smul_eq_mul, solidDir,
      solidScale, Prod.mk.injEq]
    simp [axisAngle, solidAngle]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · simp only [h]
    norm_num
    rw [← inv_inv (axisFactor a), ← sqrt_sub_eq_inv_axisFactor]
    field_simp

/-- **The framings of the legs of the first ball point to the front.** -/
theorem slabLegFraming_fst_pos (k : Fin 3) {t : ℝ} (ht : t ∈ Ico (7 / 12 : ℝ) 2)
    (hL : 9 / 8 < t → sphereLog (hopfLeg k t) ≤ 1 / 5) : 0 < (slabLegFraming k t).1 := by
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht.1
  obtain ⟨a, e, he, hS, hd, hH, hlat, -⟩ := exists_leg_point k ⟨ht0, ht.2⟩ hL
  obtain ⟨v, hv, hv2⟩ := exists_hasDerivAt_hopfSpace_leg k ht0
  set y := (legPath k t).2.1
  have hp : legPath k t = (1 / 2, y, t) := rfl
  obtain ⟨w, hw, hw1⟩ := exists_hasDerivAt_pictureCoords_solidPoint hv (hp ▸ he)
  set c := fun x => pictureCoords (solidPoint (hopfSpace holeMotion (x, y, t))) with hcd
  have hc : c (1 / 2) = (0, axisY (a, e), axisZ (a, e)) := by
    simp only [hcd, ← hp, he, pictureCoords_axis]
  have hne : c (1 / 2) ≠ 0 := by rw [hc]; exact (axisPlane_ne_zero hS).1
  have hang : ∀ᶠ v in 𝓝 (c (1 / 2)),
      pictureAngle (pictureHeight v) (pictureLatitude v) = 0 := by
    have hcH := (contDiffAt_pictureHeight hne).continuousAt
    have hlt : pictureHeight (c (1 / 2)) < crossingHeight - 1 / 10 := by
      rw [hc]
      linarith [crossingHeight_bounds.1]
    rcases hlat with h | h
    · filter_upwards [hcH.eventually_mem (Iio_mem_nhds hlt),
        hcH.eventually_mem (Iio_mem_nhds (show pictureHeight (c (1 / 2)) < -(17 / 250) by
          rw [hc]; exact h))] with z h1 h2
      exact pictureAngle_eq_zero (le_of_lt h1) (Or.inl h2)
    · have hlc : ContinuousAt pictureLatitude (c (1 / 2)) :=
        (continuous_snd.fst.continuousAt).div
          (Real.continuous_sqrt.comp (by unfold sqRadius; fun_prop)).continuousAt
          (Real.sqrt_pos.2 (sqRadius_pos hne)).ne'
      filter_upwards [hcH.eventually_mem (Iio_mem_nhds hlt),
        hlc.eventually_mem (Ioi_mem_nhds
          (show -(1 / √2) + 1 / 25 < pictureLatitude (c (1 / 2)) by
            rw [hc, (pictureLatitude_axisPlane _ _).1]; exact h))] with z h1 h2
      exact pictureAngle_eq_zero (le_of_lt h1) (Or.inr h2)
  obtain ⟨K, hK, hk⟩ := exists_hasDerivAt_slab_first hw hne hang.self_of_nhds
    (by rw [turnAboutSecond_zero]; exact hc) (Or.inr hang) hd
  have hF : HasDerivAt (fun x => (slabCoord ∘ hopfChart holeMotion) (x, y, t))
      (slabLegFraming k t) (1 / 2) :=
    HasFDerivAt.comp_hasDerivAt_of_eq (1 / 2 : ℝ)
      (differentiableAt_slabCoord_hopfChart k t ⟨ht.1, by linarith [ht.2]⟩).hasFDerivAt
      ((hasDerivAt_id (1 / 2 : ℝ)).prodMk (hasDerivAt_const (1 / 2 : ℝ) (y, t))) hp
  rw [(TangleB.hasDerivAt_coords hF).1.unique hk]
  simp only [Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, hw1]
  nlinarith [mul_pos hK (axisFactor_pos a)]

end BordismPresentation.ModularFunctor

end
