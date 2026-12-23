import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Zigzag.Member

/-!
# The stage at the start

At the time zero without straightening a stage is the zigzag.  Off the middle its turning vectors
are those of an extremum of radius one quarter, and where it is vertical and steep they are those
of the ends.

## Main results

* `TangleGeneral.DimensionOne.StageData.path_start`: the points of the zigzag.
* `TangleGeneral.DimensionOne.StageData.line_start_extremum`: the vectors of its extrema.
* `TangleGeneral.DimensionOne.StageData.line_start_end`: the vectors of its ends.
-/

open Real Set TangleGeneral.Generation HigherBord HigherTangle
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

namespace PlanarTurning

variable (P : PlanarTurning l) (M : Member k l)

/-- A clock of the kind of the extremum turns in its direction. -/
theorem direction_eq_bentDirection (up : Bool) (v : ℝ) (q : ℝ × ExtSimplex l × unitInterval)
    (hm : P.clock (q.1, q.2.1) = signOf up * middlePart v)
    (ha : P.across (q.1, q.2.1) / P.scale (q.1, q.2.1) = deriv bend v / speed v)
    (hg : P.weight (q.1, q.2.1) = 8 * max 1 (2 * |v|) / speed v) :
    P.direction M q = bentDirection M up (v, q.2) := by
  have hs : |signOf up * middlePart v| = reach v := by
    rw [abs_mul, abs_middlePart]
    cases up <;> simp [signOf]
  have hT : turnAtClock (signOf up * middlePart v) q.2.2 = turnTime v q.2.2 := by
    rw [turnAtClock, turnTime, hs]
  have hA : acrossWeight (P.across (q.1, q.2.1)) (P.scale (q.1, q.2.1))
      (signOf up * middlePart v) q.2.2 = horizontalWeight v q.2.2 := by
    rw [acrossWeight, horizontalWeight, hs, ha]
  have hC : climbWeight (P.weight (q.1, q.2.1)) (signOf up * middlePart v) q.2.2 =
      signOf up * verticalWeight v q.2.2 := by
    rw [climbWeight, verticalWeight, hg]
    cases up
    · simp only [signOf, Bool.false_eq_true, if_false, neg_one_mul]
      have e₁ : max 0 (-middlePart v - (q.2.2 : ℝ)) = -min 0 (middlePart v + q.2.2) := by
        rw [← max_neg_neg]; ring_nf
      have e₂ : min 0 (-middlePart v + (q.2.2 : ℝ)) = -max 0 (middlePart v - q.2.2) := by
        rw [← min_neg_neg]; ring_nf
      rw [e₁, e₂]
      ring
    · simp [signOf]
  simp only [direction, bentDirection, hm, hT, hA, hC]

end PlanarTurning

namespace StageData

variable (D : StageData k l) {s : ExtSimplex l} (ht : D.time s.1 = 0) (hw : D.straight s.1 ≤ 0)
include ht hw

/-- The numbers of the zigzag. -/
theorem stage_start : (D.stage s.1).mix = 0 ∧ (D.stage s.1).span = 1 ∧ D.offset s.1 = 2 := by
  simp [stage, stageAt, stageMix, stageSpan, offset, ht,
    smoothTransition.zero_of_nonpos (show 2 * D.straight s.1 ≤ 0 by linarith),
    smoothTransition.zero_of_nonpos (show 2 * D.straight s.1 - 1 ≤ 0 by linarith)]

/-- **The points of the zigzag.** -/
theorem path_start (τ : ℝ) : D.path (τ, s.1) =
    Fin.snoc (α := fun _ ↦ ℝ) (zigAcross τ • D.dir s.1) (D.sign * zigHeight τ + 2) := by
  obtain ⟨hm, hs, ho⟩ := D.stage_start ht hw
  simp [path, acrossAt, heightAt, ZigStage.across, ZigStage.height, zigMix, hm, hs, ho]

/-- The velocities and scales of the zigzag. -/
theorem turning_start (τ : ℝ) :
    D.turning.across (τ, s) = deriv zigAcross τ ∧ D.climb (τ, s) = D.sign * zigHeightSlope τ ∧
      D.turning.scale (τ, s) = max (1 / 2) |D.climb (τ, s)| ∧
      D.clockArg (τ, s) = D.climb (τ, s) / 4 ∧ D.thresholdAt (τ, s) = 1 / 2 := by
  obtain ⟨hm, hs, -⟩ := D.stage_start ht hw
  have hth : D.thresholdAt (τ, s) = 1 / 2 := by
    simp [thresholdAt, ZigStage.threshold, hm, hs]
  refine ⟨?_, by simp [climb, zigSlope, hm], ?_, by rw [clockArg, hth]; norm_num, hth⟩
  · show deriv (D.stage s.1).across τ = _
    rw [((D.stage s.1).hasDerivAt_across τ).deriv]
    simp [hm, hs]
  · show (D.stage s.1).scale τ (D.climb (τ, s)) = _
    simp [ZigStage.scale, hm, hs]

/-- **Off the middle the vectors are those of an extremum** of the radius one quarter. -/
theorem line_start_extremum (up : Bool) {τ v : ℝ} (hτ : 1 / 4 ≤ |τ|)
    (hv : v = if 0 ≤ τ then τ - 3 / 4 else τ + 3 / 4)
    (hup : signOf up = if 0 ≤ τ then D.sign else -D.sign) (t : unitInterval) :
    ∃ c : ℝ, 0 < c ∧
      D.turning.line D.member (τ, s, t) = c • bentDirection D.member up (v, s, t) := by
  obtain ⟨ha, hb, hN, hz, hth⟩ := D.turning_start ht hw τ
  have hb' : D.climb (τ, s) = 4 * (signOf up * v) := by
    rw [hb, zigHeightSlope_of_abs (by linarith), hv, hup]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (not_le.1 h)]; ring
  have habs : |D.climb (τ, s)| = 4 * |v| := by
    rw [hb', abs_mul, abs_mul, show |signOf up| = 1 by cases up <;> simp [signOf], one_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hd : deriv zigAcross τ = deriv bend v / 2 := by
    have hd' : ∀ x : ℝ, HasDerivAt bend (deriv bend x) x := fun x ↦
      (contDiff_bend.differentiable (by simp) x).hasDerivAt
    have e : HasDerivAt zigAcross ((deriv bend (τ + 3 / 4) + deriv bend (τ - 3 / 4)) / 2) τ :=
      (((hd' _).comp_add_const τ (3 / 4)).add ((hd' _).comp_sub_const τ (3 / 4))).div_const 2
    rw [e.deriv, hv]
    split_ifs with h
    · rw [abs_of_nonneg h] at hτ
      rw [deriv_bend_eq_zero (τ := τ + 3 / 4)
        ((show (1 / 2 : ℝ) ≤ τ + 3 / 4 by linarith).trans (le_abs_self _)), zero_add]
    · rw [abs_of_neg (not_le.1 h)] at hτ
      rw [deriv_bend_eq_zero (τ := τ - 3 / 4)
        ((show (1 / 2 : ℝ) ≤ -(τ - 3 / 4) by linarith).trans (neg_le_abs _)), add_zero]
  have hN' : D.turning.scale (τ, s) = speed v / 2 := by
    rw [hN, habs, speed, ← max_div_div_right (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  refine ⟨_, D.turning.lineScale_pos (τ, s) t, ?_⟩
  refine congrArg (_ • ·) (D.turning.direction_eq_bentDirection D.member up v (τ, s, t) ?_ ?_ ?_)
  · show middlePart (D.clockArg (τ, s)) = _
    rw [hz, hb', mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    cases up
    · simp only [signOf, Bool.false_eq_true, if_false, neg_one_mul, middlePart]
      rw [← min_neg_neg, neg_neg, ← max_neg_neg]
      rcases le_total v (-(1 / 2)) with h | h <;> rcases le_total v (1 / 2) with h' | h' <;>
        simp [max_def, min_def] <;> split_ifs <;> linarith
    · simp [signOf]
  · rw [ha, hd, hN', div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  · show 8 * D.thresholdAt (τ, s) * max 1 (2 * |D.clockArg (τ, s)|) / D.turning.scale (τ, s) = _
    rw [hth, hz, abs_div, habs, hN', abs_of_pos (by norm_num : (0 : ℝ) < 4),
      mul_div_cancel_left₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    field_simp

/-- **Where it is vertical and steep the vectors are those of an end.** -/
theorem line_start_end (b : Bool) {τ : ℝ} (h₁ : 1 / 2 ≤ |τ + 3 / 4|) (h₂ : 1 / 2 ≤ |τ - 3 / 4|)
    (hb : 2 ≤ signOf b * D.climb (τ, s)) (t : unitInterval) :
    ∃ c : ℝ, 0 < c ∧ D.turning.line D.member (τ, s, t) = c • endVector D.member b s t := by
  obtain ⟨ha, -, hN, hz, hth⟩ := D.turning_start ht hw τ
  have habs : |D.climb (τ, s)| = signOf b * D.climb (τ, s) := by
    cases b
    · simp only [signOf, Bool.false_eq_true, if_false, neg_one_mul] at hb ⊢
      rw [abs_of_neg (by linarith)]
    · simp only [signOf, if_true, one_mul] at hb ⊢
      rw [abs_of_pos (by linarith)]
  have hd := deriv_zigAcross_eq_zero h₁ h₂
  have hN' : D.turning.scale (τ, s) = |D.climb (τ, s)| := by
    rw [hN, max_eq_right (by linarith)]
  have hv : 1 / 2 ≤ |signOf b| := by cases b <;> norm_num [signOf]
  obtain ⟨c, hc, e⟩ : ∃ c : ℝ, 0 < c ∧
      bentLine D.member true (signOf b, s, t) = c • endVector D.member b s t := by
    refine ⟨_, bentScale_pos (signOf b) t, (bentLine_end D.member true hv s t).trans ?_⟩
    cases b <;> norm_num [signOf]
  refine ⟨((1 - (t : ℝ)) * D.turning.scale (τ, s) + t) *
    (((1 - (t : ℝ)) * speed (signOf b) + t)⁻¹ * c),
    mul_pos (D.turning.lineScale_pos (τ, s) t)
      (mul_pos (inv_pos.2 (bentScale_pos _ t)) hc), ?_⟩
  rw [mul_smul, mul_smul, ← e, bentLine, inv_smul_smul₀ (bentScale_pos _ t).ne']
  refine congrArg (_ • ·)
    (D.turning.direction_eq_bentDirection D.member true (signOf b) (τ, s, t) ?_ ?_ ?_)
  · show middlePart (D.clockArg (τ, s)) = _
    rw [hz, show signOf true = 1 from rfl, one_mul]
    cases b
    · simp only [signOf, Bool.false_eq_true, if_false, neg_one_mul] at hb ⊢
      rw [middlePart, middlePart, min_eq_right (by linarith), max_eq_left (by linarith),
        min_eq_right (by norm_num), max_eq_left (by norm_num)]
    · simp only [signOf, if_true, one_mul] at hb ⊢
      rw [middlePart, middlePart, min_eq_left (by linarith), min_eq_left (by norm_num)]
  · rw [ha, hd, zero_div, deriv_bend_eq_zero hv, zero_div]
  · show 8 * D.thresholdAt (τ, s) * max 1 (2 * |D.clockArg (τ, s)|) / D.turning.scale (τ, s) = _
    have hs : |signOf b| = 1 := by cases b <;> simp [signOf]
    rw [hth, hz, abs_div, hN', speed, hs, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      max_eq_right (show (1 : ℝ) ≤ 2 * (|D.climb (τ, s)| / 4) by linarith)]
    norm_num
    have hne : D.climb (τ, s) ≠ 0 := fun h ↦ by rw [h, mul_zero] at hb; linarith
    field_simp

end StageData

end TangleGeneral.DimensionOne
