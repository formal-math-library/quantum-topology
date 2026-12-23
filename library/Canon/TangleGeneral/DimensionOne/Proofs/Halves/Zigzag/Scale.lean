import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Stage

/-!
# The scales of the turning vectors of a stage

Where the slope of the height is within a threshold the scale is the horizontal velocity, on the
zigzag it is the scale of its extrema, and where the curve is vertical it is the vertical
velocity.

## Main definitions

* `TangleGeneral.DimensionOne.ZigStage.threshold`: the threshold.
* `TangleGeneral.DimensionOne.ZigStage.scale`: the scale.

## Main results

* `TangleGeneral.DimensionOne.ZigStage.scale_pos`: it is positive.
* `TangleGeneral.DimensionOne.ZigStage.scale_eq_deriv`: it is the velocity at small slopes.
-/

open Real Set

noncomputable section

namespace TangleGeneral.DimensionOne.ZigStage

variable (Z : ZigStage)

/-- The threshold of the slopes. -/
def threshold : ℝ :=
  (1 - Z.mix) * Z.span / 2 + Z.mix / 128

/-- It is positive. -/
theorem threshold_pos : 0 < Z.threshold := by
  obtain ⟨h₀, h₁⟩ := Z.isParams.mem
  unfold threshold
  rcases h₁.eq_or_lt with hm | hm
  · rw [hm]; norm_num
  · linarith [mul_pos (sub_pos.2 hm) (Z.span_pos hm)]

/-- It is at most one half. -/
theorem threshold_le : Z.threshold ≤ (1 - Z.mix) / 2 + Z.mix / 128 := by
  unfold threshold
  linarith [mul_le_of_le_one_right (sub_nonneg.2 Z.isParams.mem.2) Z.span_mem.2]

/-- The weight of the horizontal velocity: one within the threshold, zero beyond its double. -/
def nearness (b : ℝ) : ℝ :=
  max 0 (min 1 (2 - |b| / Z.threshold))

/-- It is at most one. -/
theorem nearness_le (b : ℝ) : Z.nearness b ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

/-- **The scale** at a parameter of vertical velocity `b`. -/
def scale (τ b : ℝ) : ℝ :=
  (1 - Z.mix) * max (Z.span / 2) |b| + Z.mix *
    (Z.nearness b * (Z.span * (Z.fade * deriv birthAcross τ + Z.tilt)) + (1 - Z.nearness b) * |b|)

/-- Within the threshold the horizontal velocity is the weight. -/
theorem nearness_of_le {b : ℝ} (h : |b| ≤ Z.threshold) : Z.nearness b = 1 := by
  have := (div_le_one Z.threshold_pos).2 h
  rw [nearness, min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The part of the cubic has no negative slope. -/
theorem deriv_cross_nonneg (τ : ℝ) : 0 ≤ Z.span * (Z.fade * deriv birthAcross τ + Z.tilt) :=
  mul_nonneg Z.span_mem.1
    (add_nonneg (mul_nonneg Z.fade_mem.1 monotone_birthAcross.deriv_nonneg) Z.tilt_nonneg)

variable {τ b : ℝ} (hb : |b| = |zigSlope Z.mix Z.centre Z.factor τ|)
include hb

/-- **At small slopes the scale is the horizontal velocity.** -/
theorem scale_eq_deriv (h : |b| ≤ Z.threshold) : Z.scale τ b = deriv Z.across τ := by
  obtain ⟨h₀, h₁⟩ := Z.isParams.mem
  rw [scale, Z.nearness_of_le h, (Z.hasDerivAt_across τ).deriv]
  rcases h₁.eq_or_lt with hm | hm
  · rw [hm]; ring
  · rw [deriv_zigAcross_near ((near_of_zigSlope_le Z.isParams (hb ▸ h.trans
      (Z.threshold_le.trans (by linarith)))).2 hm)]
    rcases le_or_gt |b| (Z.span / 2) with hle | hgt
    · rw [max_eq_left hle]; ring
    · exfalso
      rw [threshold] at h
      have hν : Z.mix / 128 ≤ Z.mix * (Z.span / 2) := by
        linarith [mul_le_mul_of_nonneg_left (Z.le_span hm) h₀]
      linarith

/-- **The scale is positive.** -/
theorem scale_pos : 0 < Z.scale τ b := by
  obtain ⟨h₀, h₁⟩ := Z.isParams.mem
  have hn : 0 ≤ Z.nearness b := le_max_left _ _
  rcases h₁.eq_or_lt with hm | hm
  · by_cases hs : |b| ≤ Z.threshold
    · rw [Z.scale_eq_deriv hb hs]
      have hν : Z.threshold = 1 / 128 := by rw [threshold, hm]; norm_num
      rw [hν, hb] at hs
      exact Z.deriv_across_pos (hs.trans (by norm_num)) (hs.trans (by rw [hm]; norm_num))
    · rw [scale, hm, sub_self, zero_mul, zero_add, one_mul]
      have hlt : Z.nearness b < 1 := by
        have := (one_lt_div Z.threshold_pos).2 (not_le.1 hs)
        exact max_lt one_pos (min_lt_of_right_lt (by linarith))
      exact add_pos_of_nonneg_of_pos (mul_nonneg hn (Z.deriv_cross_nonneg τ))
        (mul_pos (sub_pos.2 hlt) (Z.threshold_pos.trans (not_le.1 hs)))
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.2 hm) (lt_max_of_lt_left (half_pos (Z.span_pos hm))))
      (mul_nonneg h₀ (add_nonneg (mul_nonneg hn (Z.deriv_cross_nonneg τ))
        (mul_nonneg (sub_nonneg.2 (Z.nearness_le b)) (abs_nonneg b))))

omit hb in
/-- Beyond twice the threshold and one half it is the vertical velocity. -/
theorem scale_of_le (h : 2 * Z.threshold ≤ |b|) (h' : Z.mix < 1 → Z.span / 2 ≤ |b|) :
    Z.scale τ b = |b| := by
  have hn : Z.nearness b = 0 := by
    have := (le_div_iff₀ Z.threshold_pos).2 h
    rw [nearness, max_eq_left ((min_le_right _ _).trans (by linarith))]
  rw [scale, hn]
  rcases Z.isParams.mem.2.eq_or_lt with hm | hm
  · rw [hm]; ring
  · rw [max_eq_right (h' hm)]; ring

end TangleGeneral.DimensionOne.ZigStage
