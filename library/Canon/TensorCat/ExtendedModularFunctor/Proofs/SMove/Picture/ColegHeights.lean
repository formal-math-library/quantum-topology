/-
The legs of the second ball from the cut above the crossings to the coupon.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.LegHeights

/-!
# The legs of the second ball above the crossings

From the height `1 / 2` of the slab on, the legs of the second ball are in the exchanged plane of
the axes, whose slopes give their places.  They are turned by a right angle, but for the straight
ribbon: where the last stage of the motion turns its framing the turn of space follows it, and
there the ribbon is on the axis of the turn.  So all three rise and are framed to the front.

## Main results

* `BordismPresentation.ModularFunctor.slabColeg_height_small`,
  `exists_hasDerivAt_height_coleg`.
* `BordismPresentation.ModularFunctor.exists_coleg_crossing`.
* `BordismPresentation.ModularFunctor.exists_coleg_point`, `slabColeg_eq`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter RibbonGraphB
open Metric (sphere)
open DGGPR (sqRadius)

noncomputable section

namespace BordismPresentation.ModularFunctor

theorem colegShare_mem (t : ℝ) :
    smoothStep (1 / 3) (2 / 3) (3 * t) ∈ Icc (0 : ℝ) 1 ∧
      (33 / 32 < 1 - t → smoothStep (1 / 3) (2 / 3) (3 * t) = 0) :=
  ⟨⟨smoothStep_nonneg _ _ _, smoothStep_le_one _ _ _⟩,
    fun h => smoothStep_of_le (by norm_num) (by linarith)⟩

/-- **The legs of the second ball on the cone.** -/
theorem exists_coleg_cone {t : ℝ} (ht : t ∈ Ico (-(1 / 8) : ℝ) 1) :
    ∃ a e : Fin 3 → ℝ,
      (∀ k : Fin 3,
        hopfSpace turnedMotion (CGP.UnitBall.flipHeight (colegPath k t)) = (a k, 0, e k) ∧
        a k ^ 2 + e k ^ 2 = ((1 - t) / 8) ^ 2 ∧ a k ^ 2 + e k ^ 2 ≤ (9 / 64) ^ 2 ∧
        (e k ≤ 0 ∨ a k ≤ e k / 6)) ∧
      StrictMono fun k => pageSlope (axisY (a k, e k)) (axisZ (a k, e k)) := by
  obtain ⟨hμ, hμ0⟩ := colegShare_mem t
  obtain ⟨a, e, h, hm⟩ := exists_hopfSpace_cone (r := 1 - t) isSupportedFamily_turnedMotion
    isBandPath_turnedMotion hμ hμ0 ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨a, e, fun k => ⟨(h k).1, (h k).2.1, ?_, (h k).2.2⟩, hm⟩
  rw [(h k).2.1]
  exact pow_le_pow_left₀ (by linarith [ht.2]) (by linarith [ht.1]) 2

theorem hopfColeg_eq_swap {k : ℕ} {t a e : ℝ}
    (h : hopfSpace turnedMotion (CGP.UnitBall.flipHeight (colegPath k t)) = (a, 0, e)) :
    hopfColeg k t = Manifold.sphereEquiv swapTori (solidPoint (a, 0, e)) := by
  rw [hopfColeg, hopfCochart, hopfChart, h]

/-- **Near the centre of the second ball the height is `1` less the square.** -/
theorem slabColeg_height_small (k : Fin 3) {t : ℝ} (ht : t ∈ Ico (-(1 / 8) : ℝ) 1) :
    (slabColeg k t).2.2 = 1 - ((1 - t) / 8) ^ 2 / 32 ∧ 1 ≤ sphereLog (hopfColeg k t) := by
  obtain ⟨a, e, h, -⟩ := exists_coleg_cone ht
  obtain ⟨hp, h1, h2, -⟩ := h k
  obtain ⟨h0, hq, hS, hl⟩ := cone_facts (by linarith [ht.2]) h1 h2
  rw [slabColeg, hopfColeg_eq_swap hp]
  refine ⟨?_, ?_⟩
  · rw [slabCoord_height, pictureHeight_swapTori_solidPoint h0 hq]
    simp only [sqRadius]
    linear_combination -(1 / 32 : ℝ) * h1
  · rw [sphereLog_swap_plane hS]
    linarith [log_marks.2.1, log_marks.2.2, Real.log_two_gt_d9]

/-- Beyond the logarithm `1 / 2` in the exchanged plane the squared distance is at most `5 / 3`. -/
theorem square_le_of_swap_log {a e : ℝ} (hS : 0 < axisSquare (a, e))
    (h : 1 / 2 ≤ sphereLog (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e)))) :
    axisSquare (a, e) ≤ 5 / 3 := by
  rw [sphereLog_swap_plane hS] at h
  exact square_le_of_log_le hS (by linarith [Real.log_two_lt_d9])

/-- Below the cone the logarithm grows. -/
theorem exists_hasDerivAt_log_coleg (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) (-(1 / 16))) :
    ∃ l > 0, HasDerivAt (fun s => sphereLog (hopfColeg k s)) l t := by
  rcases fin_three_cases k with rfl | hk
  · exact exists_hasDerivAt_logRadius_hopfColeg_zero ⟨ht.1.le, ht.2⟩
  · exact exists_hasDerivAt_logRadius_hopfColeg hk ht

/-- Below the cone the logarithm is at least `1 / 2` up from where it is. -/
theorem coleg_log_mono (k : Fin 3) {t s : ℝ} (ht : -1 < t) (hts : t ≤ s) (hs : s < -(1 / 16)) :
    sphereLog (hopfColeg k t) ≤ sphereLog (hopfColeg k s) := by
  have hd : ∀ u ∈ Icc t s, ∃ l > 0, HasDerivAt (fun r => sphereLog (hopfColeg k r)) l u :=
    fun u hu => exists_hasDerivAt_log_coleg k ⟨by linarith [hu.1], by linarith [hu.2]⟩
  exact monotoneOn_of_deriv_nonneg (convex_Icc t s)
    (fun u hu => (hd u hu).choose_spec.2.continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).choose_spec.2.differentiableAt.differentiableWithinAt)
    (fun u hu => by
      rw [(hd u (interior_subset hu)).choose_spec.2.deriv]
      exact (hd u (interior_subset hu)).choose_spec.1.le)
    (left_mem_Icc.2 hts) (right_mem_Icc.2 hts) hts

/-- **The height of a leg of the second ball rises.** -/
theorem exists_hasDerivAt_height_coleg (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hL : t < -(1 / 8) → 1 / 2 ≤ sphereLog (hopfColeg k t)) :
    ∃ d > 0, HasDerivAt (fun s => (slabColeg k s).2.2) d t := by
  rcases lt_or_ge (-(1 / 8)) t with h | h
  · refine ⟨(1 - t) / 1024, by linarith [ht.2], ?_⟩
    have h1 : HasDerivAt (fun s : ℝ => 1 - ((1 - s) / 8) ^ 2 / 32) ((1 - t) / 1024) t :=
      ((((hasDerivAt_id t).const_sub 1).div_const 8).pow 2 |>.div_const 32 |>.const_sub 1
        ).congr_deriv (by simp; ring)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds h ht.2] with s hs
    exact (slabColeg_height_small k ⟨hs.1.le, hs.2⟩).1
  have hl : 1 / 2 ≤ sphereLog (hopfColeg k t) := by
    rcases h.eq_or_lt with rfl | h'
    · linarith [(slabColeg_height_small k ⟨le_rfl, ht.2⟩).2]
    · exact hL h'
  obtain ⟨l, hl0, hlog⟩ := exists_hasDerivAt_log_coleg k (t := t) ⟨ht.1, by linarith⟩
  have hgauge : ∃ b < 0,
      HasDerivAt (fun s => spaceGauge (flipSpace (pictureCoords (hopfColeg k s)))) b t := by
    have hflip : ∀ {a e : ℝ}, 0 < axisSquare (a, e) → |bandHeight e| < 1 / 4 →
        spaceGauge (flipSpace (pictureCoords (Manifold.sphereEquiv swapTori
          (solidPoint (a, 0, e))))) = a ^ 2 + e ^ 2 := fun hS hb => by
      rw [pictureCoords_swap_axis hS, (logRadius_flip_axis hS).1, ← pictureCoords_axis,
        spaceGauge_axis hb]
    rcases fin_three_cases k with rfl | hk
    · obtain ⟨d, hd, hE⟩ := exists_hasDerivAt_equatorRadius (τ := -t)
        ⟨by linarith, by linarith [ht.1]⟩
      have hR := equatorRadius_pos (τ := -t) (by linarith)
      have hsq : HasDerivAt (fun s => equatorRadius (-s) ^ 2)
          (-(2 * (equatorRadius (-t) * d))) t :=
        ((HasDerivAt.comp (h₂ := equatorRadius) t hE (hasDerivAt_neg t)).fun_pow 2).congr_deriv
          (by simp; ring)
      refine ⟨_, neg_neg_of_pos (by positivity), hsq.congr_of_eventuallyEq ?_⟩
      filter_upwards [Iio_mem_nhds (show t < -(1 / 16) by linarith)] with s hs
      rw [Fin.val_zero, hopfColeg_equator (le_of_lt hs),
        hflip (axisSquare_equator (equatorRadius_pos (by linarith [mem_Iio.1 hs])))
          (by simp [bandHeight])]
      ring
    · obtain ⟨hR, hR', -⟩ := axisRadius_mem (τ := -t) ⟨by linarith, by linarith [ht.1]⟩
      have hσ := axisSide_cases (k : ℕ)
      set σ := axisSide (k : ℕ) with hσd
      have hS : axisSquare (0, σ * axisRadius (-t)) ≤ 5 / 3 := by
        rw [hopfColeg_axis hk (by linarith)] at hl
        exact square_le_of_swap_log (axisSquare_side hσ hR hR') hl
      have hd := hasDerivAt_axisRadius_neg (show t ≤ 0 by linarith)
      have hdp := deriv_axisRadius_pos (τ := -t) (by linarith)
      have hsq : HasDerivAt (fun s => axisRadius (-s) ^ 2)
          (-(2 * (axisRadius (-t) * deriv axisRadius (-t)))) t :=
        (hd.fun_pow 2).congr_deriv (by simp; ring)
      refine ⟨_, neg_neg_of_pos (by positivity), hsq.congr_of_eventuallyEq ?_⟩
      have hc : ContinuousAt (fun s => |bandHeight (σ * axisRadius (-s))|) t := by
        have := hd.continuousAt
        simp only [bandHeight]
        fun_prop
      filter_upwards [Ioo_mem_nhds ht.1 (show t < -(1 / 16) by linarith),
        hc.eventually_mem (Iio_mem_nhds (axis_side_bounds hσ hR hR' hS).2.2.1)] with s hs hs'
      obtain ⟨hRs, hRs', -⟩ := axisRadius_mem (τ := -s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      rw [hopfColeg_axis hk hs.2.le, ← hσd, hflip (axisSquare_side hσ hRs hRs') hs']
      rcases hσ with e | e <;> rw [e] <;> ring
  obtain ⟨d, hd, hH⟩ := exists_hasDerivAt_pictureHeight
    (c := fun s => pictureCoords (hopfColeg k s)) hl0 hlog
    (fun h' => by
      simp only [sphereLog] at hl
      linarith [log_marks.2.1, Real.log_two_gt_d9])
    (fun _ => hgauge)
  exact ⟨5 / 8 * d, by positivity, ((hH.add_const (1 / 4)).const_mul (5 / 8 : ℝ))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun s => slabCoord_height _)⟩

/-- **Where the legs of the second ball reach the lower cut.** -/
theorem exists_coleg_crossing (k : Fin 3) : ∃ c a : ℝ, -(5 / 6) < c ∧ c < a ∧ a < -(1 / 8) ∧
    (slabColeg k a).2.2 = 1 / 2 ∧
    ∀ t ∈ Ico c (-(1 / 8) : ℝ), 1 / 2 ≤ sphereLog (hopfColeg k t) := by
  set L := fun s => sphereLog (hopfColeg k s) with hLd
  have hd : ∀ t ∈ Icc (-(5 / 6) : ℝ) (-(1 / 8)), ∃ l > 0, HasDerivAt L l t := fun t ht =>
    exists_hasDerivAt_log_coleg k ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hc : ContinuousOn L (Icc (-(5 / 6)) (-(1 / 8))) := fun t ht => by
    obtain ⟨l, -, h⟩ := hd t ht
    exact h.continuousAt.continuousWithinAt
  have hhi : 1 ≤ L (-(1 / 8)) := (slabColeg_height_small k ⟨le_rfl, by norm_num⟩).2
  have hlo : L (-(5 / 6)) < 1 / 2 := by
    simp only [hLd]
    have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 19 / 10 by norm_num)
    rcases fin_three_cases k with rfl | hk
    · rw [Fin.val_zero, hopfColeg_equator (by norm_num), neg_neg,
        sphereLog_swap_plane (axisSquare_equator (equatorRadius_pos (by norm_num)))]
      linarith [Real.log_le_log (by norm_num) axisSquare_near_face.1, Real.log_two_lt_d9]
    · obtain ⟨hR0, hR', -⟩ := axisRadius_mem (τ := 5 / 6) ⟨by norm_num, by norm_num⟩
      rw [hopfColeg_axis hk (by norm_num), neg_neg,
        sphereLog_swap_plane (axisSquare_side (axisSide_cases k) hR0 hR')]
      linarith [Real.log_le_log (by norm_num) (axisSquare_near_face.2 _ (axisSide_cases k)),
        Real.log_two_lt_d9]
  obtain ⟨c, hc', hLc⟩ := intermediate_value_Ioo (by norm_num) hc
    (show (1 / 2 : ℝ) ∈ Ioo (L (-(5 / 6))) (L (-(1 / 8))) from ⟨hlo, by linarith⟩)
  obtain ⟨a, ha, hLa⟩ := intermediate_value_Ioo hc'.2.le
    (hc.mono (Icc_subset_Icc hc'.1.le le_rfl))
    (show (11 / 20 : ℝ) ∈ Ioo (L c) (L (-(1 / 8))) from ⟨by rw [hLc]; norm_num, by linarith⟩)
  refine ⟨c, a, hc'.1, ha.1, ha.2, ?_, fun t ht => ?_⟩
  · rw [slabColeg, slabCoord_height, pictureHeight_middle
      (w := pictureCoords (hopfColeg k a)) (by
        change L a ∈ _
        rw [hLa]
        norm_num)]
    change 5 / 8 * (L a + 1 / 4) = 1 / 2
    rw [hLa]
    norm_num
  · exact hLc.ge.trans (coleg_log_mono k (by linarith [hc'.1]) ht.1 (by linarith [ht.2]))

/-- From the height `27 / 20 - (17 / 128) ^ 2 / 20` on down the step of the top is over. -/
theorem slabColeg_height_le (k : Fin 3) {t : ℝ} (ht : t ∈ Ioc (-1 : ℝ) (-(1 / 16)))
    (hL : t < -(1 / 8) → 1 / 2 ≤ sphereLog (hopfColeg k t)) :
    (slabColeg k t).2.2 ≤ 1 - (17 / 128) ^ 2 / 32 := by
  rcases le_or_gt (-(1 / 8)) t with h | h
  · rw [(slabColeg_height_small k ⟨h, by linarith [ht.2]⟩).1]
    have := pow_le_pow_left₀ (by norm_num) (show (17 / 128 : ℝ) ≤ (1 - t) / 8 by linarith [ht.2]) 2
    linarith
  have hd : ∀ u ∈ Icc t (-(1 / 8)), ∃ d > 0, HasDerivAt (fun s => (slabColeg k s).2.2) d u :=
    fun u hu => exists_hasDerivAt_height_coleg k ⟨by linarith [hu.1, ht.1], by linarith [hu.2]⟩
      fun hu' => (hL h).trans (coleg_log_mono k ht.1 hu.1 (by linarith))
  have hm : StrictMonoOn (fun s => (slabColeg k s).2.2) (Icc t (-(1 / 8))) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun u hu => (hd u hu).choose_spec.2.continuousAt.continuousWithinAt) fun u hu => by
        rw [(hd u (interior_subset hu)).choose_spec.2.deriv]
        exact (hd u (interior_subset hu)).choose_spec.1
  refine (hm.monotoneOn (left_mem_Icc.2 h.le) (right_mem_Icc.2 h.le) h.le).trans ?_
  show (slabColeg k (-(1 / 8))).2.2 ≤ _
  rw [(slabColeg_height_small k ⟨le_rfl, by norm_num⟩).1]
  norm_num

/-- Above the crossings all is turned by a right angle but the back and the front. -/
theorem pictureAngle_eq_right {h a : ℝ} (hh : crossingHeight + 1 / 10 ≤ h)
    (ha : 39 / 40 ≤ h ∨ -(1 / √2) + 1 / 25 ≤ a)
    (hf : 27 / 20 - (131 / 1000) ^ 2 / 20 ≤ h ∨ a ≤ 9 / 10) : pictureAngle h a = π / 2 := by
  have hfront : frontSwitch a * (1 - topStep h) = 0 := by
    rcases hf with hf | hf
    · rw [topStep, smoothStep_of_ge (by norm_num) hf, sub_self, mul_zero]
    · rw [frontSwitch_of_le hf, zero_mul]
  rcases ha with ha | ha
  · rw [pictureAngle_of_ge ha, hfront, sub_zero, mul_one]
  · rw [pictureAngle, crossingStep, smoothStep_of_ge (by linarith) hh, crossingSwitch_of_ge ha]
    linear_combination -(π / 2) * hfront

theorem continuousAt_pictureLatitude {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) :
    ContinuousAt pictureLatitude v :=
  (continuous_snd.fst.continuousAt).div
    (Real.continuous_sqrt.comp (by unfold sqRadius; fun_prop)).continuousAt
    (Real.sqrt_pos.2 (sqRadius_pos hv)).ne'

/-- The latitude in the exchanged plane. -/
theorem pictureLatitude_swap_axis {a e : ℝ} (h : 0 < axisSquare (a, e)) :
    pictureLatitude (pictureCoords (Manifold.sphereEquiv swapTori (solidPoint (a, 0, e)))) =
      axisY (a, e) / √(axisSquare (a, e)) := by
  rw [pictureCoords_swap_axis h,
    show ((2 / axisSquare (a, e) * axisZ (a, e), 2 / axisSquare (a, e) * axisY (a, e), 0) :
      ℝ × ℝ × ℝ) = (2 / axisSquare (a, e)) • (axisZ (a, e), axisY (a, e), 0) by simp,
    pictureLatitude_smul (div_pos two_pos h), (pictureLatitude_axisPlane _ _).2]
  rfl

/-- **A leg of the second ball above the crossings**: in the exchanged plane, off the pole of the
page, turned by a right angle or on the axis of the turn; beyond the cone in its window. -/
theorem exists_coleg_point (k : Fin 3) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1)
    (hL : t < -(1 / 8) → 1 / 2 ≤ sphereLog (hopfColeg k t)) :
    ∃ a e : ℝ, hopfSpace turnedMotion (CGP.UnitBall.flipHeight (colegPath k t)) = (a, 0, e) ∧
      0 < axisSquare (a, e) ∧
      axisY (a, e) + axisZ (a, e) ≤ 9 / 10 * (√2 * √(axisY (a, e) ^ 2 + axisZ (a, e) ^ 2)) ∧
      ((k ≠ 0 ∨ -(3 / 64) ≤ t) ∧ (∀ᶠ v in 𝓝 (pictureCoords (hopfColeg k t)),
          pictureAngle (pictureHeight v) (pictureLatitude v) = π / 2) ∨
        k = 0 ∧ t < -(3 / 64) ∧ e = 0 ∧ 0 < a) ∧
      (t < -(1 / 8) →
        (k = 0 → 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))) < 1 / 4) ∧
        (k = 1 → 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))) ∈
          Ioo (1 / 4 : ℝ) (1 / 2)) ∧
        (k = 2 → 3 / 4 < 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))))) := by
  have hinv := invSqrtTwo_mem.1
  have hcr := crossingHeight_bounds.2
  rcases le_or_gt (-(1 / 8)) t with h | h
  · obtain ⟨a, e, hc, -⟩ := exists_coleg_cone ⟨h, ht.2⟩
    obtain ⟨hp, h1, h2, h3⟩ := hc k
    obtain ⟨h0, hq, hS, -⟩ := cone_facts (by linarith [ht.2]) h1 h2
    refine ⟨a k, e k, hp, hS, axis_offRay_of_small h2 h3, ?_, fun h' => absurd h (not_le.2 h')⟩
    have hH := pictureHeight_swapTori_solidPoint h0 hq
    simp only [sqRadius] at hH
    have hlat := pictureLatitude_swap_axis hS
    rw [← hopfColeg_eq_swap hp] at hH hlat
    have hne : pictureCoords (hopfColeg k t) ≠ 0 := by
      rw [hopfColeg_eq_swap hp, pictureCoords_swap_axis hS,
        show ((2 / axisSquare (a k, e k) * axisZ (a k, e k),
          2 / axisSquare (a k, e k) * axisY (a k, e k), 0) : ℝ × ℝ × ℝ) =
          (2 / axisSquare (a k, e k)) • (axisZ (a k, e k), axisY (a k, e k), 0) by simp]
      exact smul_ne_zero (div_pos two_pos hS).ne' (axisPlane_ne_zero hS).2
    have hcH := (contDiffAt_pictureHeight hne).continuousAt
    rcases le_or_gt (-(3 / 64)) t with h' | h'
    · refine Or.inl ⟨Or.inr h', ?_⟩
      have hpow := pow_le_pow_left₀ (by linarith [ht.2] : 0 ≤ (1 - t) / 8)
        (show (1 - t) / 8 ≤ 67 / 512 by linarith) 2
      filter_upwards [hcH.eventually_mem (Ioi_mem_nhds
        (show 27 / 20 - (131 / 1000) ^ 2 / 20 < pictureHeight (pictureCoords (hopfColeg k t)) by
          rw [hH]; linarith))] with z hz
      exact pictureAngle_eq_right (by linarith [mem_Ioi.1 hz])
        (Or.inl (by linarith [mem_Ioi.1 hz])) (Or.inl (le_of_lt hz))
    have hT : hopfSpace turnedMotion (CGP.UnitBall.flipHeight (colegPath k t)) =
        ((1 - t) / 8) • slabDir turnedMotion (1 / 2, holePlace k, 1 - t) := by
      rw [hopfSpace_eq_ray isSupportedFamily_turnedMotion
        (show (CGP.UnitBall.flipHeight (colegPath k t)).2.2 ≤ 9 / 8 by
          simp only [CGP.UnitBall.flipHeight, colegPath]; linarith),
        colegPath_of_le k (by linarith)]
      rfl
    rcases fin_three_cases k with rfl | hk
    · refine Or.inr ⟨rfl, h', ?_⟩
      rw [hp, Fin.val_zero, slabDir_first _ _ (by norm_num)] at hT
      simp only [sub_self, Complex.ofReal_zero, zero_mul] at hT
      rw [turnedMotion_centre_of_ge] at hT
      · simp [bandDir, Prod.ext_iff] at hT
        exact ⟨hT.2, by rw [hT.1]; linarith [ht.2]⟩
      · refine (smoothStep_midpoint (by norm_num)).symm.le.trans
          (monotone_smoothStep (by norm_num) ?_)
        linarith
    · refine Or.inl ⟨Or.inl fun e => by subst e; simp at hk, ?_⟩
      have hpol := slabDir_hole_polar isSupportedFamily_turnedMotion (1 - t)
      have hmem := slabDir_mem (Θ := turnedMotion) (1 / 2, holePlace k, 1 - t)
      set d := slabDir turnedMotion (1 / 2, holePlace k, 1 - t) with hd
      have hd3 : √3 / 2 ≤ |d.2.2| := by
        rcases hk with hk | hk <;> rw [hd, hk]
        · exact le_abs.2 (Or.inr (by linarith [hpol.1]))
        · exact hpol.2.trans (le_abs_self _)
      have hsteep : a k ≤ 3 / 5 * |e k| := by
        rw [hp] at hT
        obtain ⟨ea, -, ee⟩ : a k = (1 - t) / 8 * d.1 ∧ (0 : ℝ) = (1 - t) / 8 * d.2.1 ∧
            e k = (1 - t) / 8 * d.2.2 := by simpa [Prod.ext_iff] using hT
        have hu : d.1 ^ 2 + d.2.1 ^ 2 + d.2.2 ^ 2 = 1 := hmem
        have h3' : (17 / 10 : ℝ) ≤ √3 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
        have hd1 : d.1 ≤ 3 / 5 * |d.2.2| := by
          have h9 : (√3 / 2) ^ 2 ≤ d.2.2 ^ 2 := by
            rw [← sq_abs d.2.2]
            exact pow_le_pow_left₀ (by positivity) hd3 2
          rw [div_pow, Real.sq_sqrt (by norm_num)] at h9
          nlinarith [sq_nonneg d.2.1, sq_nonneg (d.1 - 1 / 2), Real.sqrt_nonneg 3]
        rw [ea, ee, abs_mul, abs_of_pos (show 0 < (1 - t) / 8 by linarith [ht.2])]
        nlinarith [mul_le_mul_of_nonneg_left hd1 (show 0 ≤ (1 - t) / 8 by linarith [ht.2])]
      have hlt : pictureLatitude (pictureCoords (hopfColeg k t)) < 9 / 10 := by
        rw [hlat]
        exact latitude_lt_of_small h2 hsteep hS
      have hhi : (39 / 40 : ℝ) < pictureHeight (pictureCoords (hopfColeg k t)) := by
        rw [hH]
        linarith [sq_nonneg (a k), sq_nonneg (e k)]
      filter_upwards [hcH.eventually_mem (Ioi_mem_nhds hhi),
        (continuousAt_pictureLatitude hne).eventually_mem (Iio_mem_nhds hlt)] with z hz hz'
      exact pictureAngle_eq_right (by linarith [mem_Ioi.1 hz]) (Or.inl (le_of_lt hz))
        (Or.inr (le_of_lt hz'))
  have hl := hL h
  rcases fin_three_cases k with rfl | hk
  · have he : hopfSpace turnedMotion (CGP.UnitBall.flipHeight (colegPath 0 t)) =
        (equatorRadius (-t), 0, 0) := by
      rw [colegPath_of_le 0 (by linarith), CGP.UnitBall.flipHeight]
      rw [hopfSpace_equator turnedMotion_one_centre (show (17 : ℝ) / 16 ≤ 1 - t by linarith),
        show 1 - t - 1 = -t by ring]
    have hR := equatorRadius_pos (τ := -t) (by linarith)
    obtain ⟨hw, hoff, -⟩ := equator_window hR
    exact ⟨_, 0, he, axisSquare_equator hR, hoff,
      Or.inr ⟨rfl, by linarith, rfl, hR⟩,
      fun _ => ⟨fun _ => hw, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩⟩
  · obtain ⟨hR, hR', -⟩ := axisRadius_mem (τ := -t) ⟨by linarith, by linarith [ht.1]⟩
    have he : hopfSpace turnedMotion (CGP.UnitBall.flipHeight (colegPath k t)) =
        (0, 0, axisSide k * axisRadius (-t)) := by
      rw [colegPath_of_le k (by linarith), CGP.UnitBall.flipHeight]
      rw [hopfSpace_side isSupportedFamily_turnedMotion hk (by linarith),
        show 1 - t - 1 = -t by ring]
    have hσ := axisSide_cases (k : ℕ)
    rw [hopfColeg_eq_swap he] at hl
    obtain ⟨hS0, hθ, -, hlat, hoff⟩ := axis_side_bounds hσ hR hR'
      (square_le_of_swap_log (axisSquare_side hσ hR hR') hl)
    refine ⟨0, _, he, hS0, hoff, Or.inl ⟨Or.inl fun e => by subst e; simp at hk, ?_⟩,
      fun _ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩⟩
    · rw [hopfColeg_eq_swap he]
      set v := pictureCoords (Manifold.sphereEquiv swapTori
        (solidPoint (0, 0, axisSide k * axisRadius (-t)))) with hv
      have hne : v ≠ 0 := by
        rw [hv, pictureCoords_swap_axis_zero (axisAngle_side hσ hR hR').1]
        simp
      have hH : 1 / 2 ≤ pictureHeight v := by
        rcases le_total (logRadius v) 1 with h' | h'
        · rw [pictureHeight_middle ⟨le_trans (by norm_num) hl, h'⟩]
          exact hl
        · linarith [one_le_pictureHeight_of_logRadius_ge hne h']
      have hY : axisY (0, axisSide k * axisRadius (-t)) ≤ 0 := by
        rw [axisY_zero_fst]
        linarith [Real.cos_le_one (axisAngle (axisSide (k : ℕ) * axisRadius (-t)))]
      filter_upwards [(contDiffAt_pictureHeight hne).continuousAt.eventually_mem
          (Ioi_mem_nhds (show crossingHeight + 1 / 10 < pictureHeight v by linarith)),
        (continuousAt_pictureLatitude hne).eventually_mem (Ioo_mem_nhds
          (show -(1 / √2) + 1 / 25 < pictureLatitude v by
            rw [hv, pictureLatitude_swap_axis hS0]; linarith)
          (show pictureLatitude v < 9 / 10 by
            rw [hv, pictureLatitude_swap_axis hS0]
            linarith [div_nonpos_of_nonpos_of_nonneg hY
              (Real.sqrt_nonneg (axisSquare (0, axisSide k * axisRadius (-t))))]))] with z hz hz'
      exact pictureAngle_eq_right (le_of_lt hz) (Or.inr hz'.1.le) (Or.inr hz'.2.le)
    · subst h
      simp at hk
    · subst h
      have e1 : axisSide ((1 : Fin 3) : ℕ) * axisRadius (-t) = -axisRadius (-t) := by
        simp [axisSide]
      rw [e1] at hθ ⊢
      exact (axis_side_window hR).1 hθ
    · subst h
      have e2 : axisSide ((2 : Fin 3) : ℕ) * axisRadius (-t) = axisRadius (-t) := by
        simp [axisSide]
      rw [e2] at hθ ⊢
      exact (axis_side_window hR).2 hθ

/-- **The place of a leg of the second ball in the slab is that of its slope.** -/
theorem slabColeg_eq (k : Fin 3) {t a e : ℝ}
    (he : hopfSpace turnedMotion (CGP.UnitBall.flipHeight (colegPath k t)) = (a, 0, e))
    (hS : 0 < axisSquare (a, e))
    (hΩ : (∀ᶠ v in 𝓝 (pictureCoords (hopfColeg k t)),
        pictureAngle (pictureHeight v) (pictureLatitude v) = π / 2) ∨ e = 0) :
    (slabColeg k t).1 = 1 / 2 ∧
      (slabColeg k t).2.1 = 1 / 2 + slabShrink (pageSlope (axisY (a, e)) (axisZ (a, e))) := by
  have hv := pictureCoords_swap_axis hS
  rw [← hopfColeg_eq_swap he] at hv
  have hk := div_pos two_pos hS
  have hne : pictureCoords (hopfColeg k t) ≠ 0 := by
    rw [hv, show ((2 / axisSquare (a, e) * axisZ (a, e), 2 / axisSquare (a, e) * axisY (a, e), 0) :
      ℝ × ℝ × ℝ) = (2 / axisSquare (a, e)) • (axisZ (a, e), axisY (a, e), 0) by simp]
    exact smul_ne_zero hk.ne' (axisPlane_ne_zero hS).2
  have h : turnAboutSecond (pictureAngle (pictureHeight (pictureCoords (hopfColeg k t)))
      (pictureLatitude (pictureCoords (hopfColeg k t)))) (pictureCoords (hopfColeg k t)) =
      (0, 2 / axisSquare (a, e) * axisY (a, e), 2 / axisSquare (a, e) * axisZ (a, e)) := by
    rcases hΩ with h | rfl
    · rw [h.self_of_nhds, hv]
      exact axisPlane_turn (a, e)
    · rw [hv]
      simp [turnAboutSecond, axisZ, axisAngle, bandHeight]
  have hs := slabCoord_page hne hk h
  exact ⟨congrArg Prod.fst hs, congrArg (fun p => p.2.1) hs⟩

end BordismPresentation.ModularFunctor

end
