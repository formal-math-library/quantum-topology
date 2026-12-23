import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum

/-!
# Turning the velocity of a planar curve

A velocity in the plane of a horizontal unit vector and the vertical, `a` and `b`, is turned to
the upward vector by a straight rotation in that plane up to a reach and by the turn after it.  The
reach is the absolute value of a clock `m` with `b = scale * weight * m`; where it is short the
horizontal velocity is the scale, so at a horizontal velocity the vectors are the turn itself.

## Main definitions

* `TangleGeneral.DimensionOne.PlanarTurning`: scales, clocks and weights for a velocity.
* `TangleGeneral.DimensionOne.PlanarTurning.line`: the turning vectors.

## Main results

* `TangleGeneral.DimensionOne.PlanarTurning.line_ne_zero`, `continuous_line`: they are admissible.
* `TangleGeneral.DimensionOne.PlanarTurning.line_zero`, `line_one`: their two ends.
-/

open Set Function HigherBord TangleGeneral.Generation

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ}

/-- The velocities in the plane of the start of a turn and the vertical, with the scales, clocks
and weights by which they are turned. -/
structure PlanarTurning (l : ℕ) where
  /-- The horizontal velocity. -/
  across : ℝ × ExtSimplex l → ℝ
  /-- The vertical velocity. -/
  climb : ℝ × ExtSimplex l → ℝ
  /-- The scale. -/
  scale : ℝ × ExtSimplex l → ℝ
  /-- The clock, whose absolute value is the reach. -/
  clock : ℝ × ExtSimplex l → ℝ
  /-- The weight of the vertical velocity. -/
  weight : ℝ × ExtSimplex l → ℝ
  /-- All are continuous. -/
  continuous_across : Continuous across
  /-- The scale is continuous. -/
  continuous_scale : Continuous scale
  /-- The clock is continuous. -/
  continuous_clock : Continuous clock
  /-- The weight is continuous. -/
  continuous_weight : Continuous weight
  /-- The scale is positive. -/
  scale_pos : ∀ q, 0 < scale q
  /-- The reach is at most one half. -/
  clock_mem : ∀ q, |clock q| ≤ 1 / 2
  /-- The weight does not vanish before the reach. -/
  weight_ne_zero : ∀ q, clock q ≠ 0 → weight q ≠ 0
  /-- The vertical velocity. -/
  climb_eq : ∀ q, climb q = scale q * (weight q * clock q)
  /-- Where the reach is short the horizontal velocity is the scale. -/
  across_eq : ∀ q, |clock q| < 1 / 8 → across q = scale q

namespace PlanarTurning

variable (P : PlanarTurning l) (M : Member k l)

/-- The time in the turn. -/
def turnAtClock (m : ℝ) (t : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (((t : ℝ) - |m|) / (1 - |m|))

/-- The horizontal correction. -/
def acrossWeight (a N m : ℝ) (t : unitInterval) : ℝ :=
  max 0 (1 - (t : ℝ) / max (1 / 8) |m|) * (a / N - 1)

/-- The vertical correction. -/
def climbWeight (g m : ℝ) (t : unitInterval) : ℝ :=
  g * (max 0 (m - (t : ℝ)) + min 0 (m + (t : ℝ)))

/-- The turning vectors up to the scale. -/
def direction (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  M.turn (q.2.1, turnAtClock (P.clock (q.1, q.2.1)) q.2.2) +
    acrossWeight (P.across (q.1, q.2.1)) (P.scale (q.1, q.2.1)) (P.clock (q.1, q.2.1)) q.2.2 •
      startVector M q.2.1 +
    climbWeight (P.weight (q.1, q.2.1)) (P.clock (q.1, q.2.1)) q.2.2 •
      Pi.single (Fin.last k) 1

/-- **The turning vectors.** -/
def line (q : ℝ × ExtSimplex l × unitInterval) : Fin (k + 1) → ℝ :=
  ((1 - (q.2.2 : ℝ)) * P.scale (q.1, q.2.1) + q.2.2) • P.direction M q

/-- Their scale is positive. -/
theorem lineScale_pos (q : ℝ × ExtSimplex l) (t : unitInterval) :
    0 < (1 - (t : ℝ)) * P.scale q + t := by
  rcases t.2.1.eq_or_lt with h | h
  · simp [← h, P.scale_pos q]
  · nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (P.scale_pos q).le]

/-- After the reach there is no correction. -/
theorem weights_of_le {q : ℝ × ExtSimplex l} {t : unitInterval} (h : |P.clock q| ≤ t) :
    acrossWeight (P.across q) (P.scale q) (P.clock q) t = 0 ∧
      climbWeight (P.weight q) (P.clock q) t = 0 := by
  constructor
  · rcases le_or_gt (1 / 8 : ℝ) |P.clock q| with h' | h'
    · rw [acrossWeight, max_eq_right h',
        max_eq_left (sub_nonpos.2 ((one_le_div (by linarith)).2 h)), zero_mul]
    · rw [acrossWeight, P.across_eq q h', div_self (P.scale_pos q).ne', sub_self, mul_zero]
  · obtain ⟨h₁, h₂⟩ := abs_le.1 h
    rw [climbWeight, max_eq_left (sub_nonpos.2 h₂), min_eq_left (by linarith), add_zero, mul_zero]

/-- Before the reach the turn has not started. -/
theorem turnAtClock_of_le {m : ℝ} {t : unitInterval} (hm : |m| ≤ 1 / 2) (h : (t : ℝ) ≤ |m|) :
    turnAtClock m t = 0 :=
  projIcc_of_le_left zero_le_one
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

/-- **The turning vectors do not vanish.** -/
theorem line_ne_zero (q : ℝ × ExtSimplex l × unitInterval) : P.line M q ≠ 0 := by
  refine smul_ne_zero (P.lineScale_pos _ _).ne' fun e ↦ ?_
  rcases le_or_gt |P.clock (q.1, q.2.1)| q.2.2 with h | h
  · obtain ⟨h₁, h₂⟩ := P.weights_of_le h
    simp only [direction, h₁, h₂, zero_smul, add_zero] at e
    exact M.turn_ne_zero _ e
  · have e' := congrFun e (Fin.last k)
    rw [direction, turnAtClock_of_le (P.clock_mem _) h.le, M.turn_zero] at e'
    simp [startVector, climbWeight] at e'
    have hg := P.weight_ne_zero (q.1, q.2.1) fun h0 ↦ by
      rw [h0, abs_zero] at h; linarith [q.2.2.2.1]
    rcases lt_abs.1 h with h' | h'
    · rw [max_eq_right (by linarith), min_eq_left (by linarith [q.2.2.2.1]), add_zero] at e'
      rcases e' with e' | e' <;> [exact hg e'; linarith]
    · rw [max_eq_left (by linarith [q.2.2.2.1]), min_eq_right (by linarith), zero_add] at e'
      rcases e' with e' | e' <;> [exact hg e'; linarith]

/-- **The turning vectors are continuous.** -/
theorem continuous_line : Continuous (P.line M) := by
  have hp : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ (q.1, q.2.1) :=
    continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have ht : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ (q.2.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hm := P.continuous_clock.comp hp
  have hN := P.continuous_scale.comp hp
  have hT : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦
      turnAtClock (P.clock (q.1, q.2.1)) q.2.2 :=
    continuous_projIcc.comp ((ht.sub hm.abs).div (continuous_const.sub hm.abs) fun q ↦ by
      have : |P.clock (q.1, q.2.1)| ≤ 1 / 2 := P.clock_mem _
      show (1 : ℝ) - |P.clock (q.1, q.2.1)| ≠ 0
      linarith)
  have hh : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦
      acrossWeight (P.across (q.1, q.2.1)) (P.scale (q.1, q.2.1)) (P.clock (q.1, q.2.1))
        q.2.2 :=
    (continuous_const.max (continuous_const.sub (ht.div (continuous_const.max hm.abs) fun q ↦
      (lt_max_of_lt_left (by norm_num)).ne'))).mul
        (((P.continuous_across.comp hp).div hN fun q ↦ (P.scale_pos _).ne').sub continuous_const)
  have hv : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦
      climbWeight (P.weight (q.1, q.2.1)) (P.clock (q.1, q.2.1)) q.2.2 :=
    (P.continuous_weight.comp hp).mul
      ((continuous_const.max (hm.sub ht)).add (continuous_const.min (hm.add ht)))
  have hu : Continuous fun q : ℝ × ExtSimplex l × unitInterval ↦ startVector M q.2.1 :=
    (M.smooth_dir.continuous.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_snd))).finSnoc continuous_const
  exact (((continuous_const.sub ht).mul hN).add ht).smul
    (((M.continuous_turn.comp ((continuous_fst.comp continuous_snd).prodMk hT)).add
      (hh.smul hu)).add (hv.smul continuous_const))

/-- **They start at the velocity.** -/
theorem line_zero (τ : ℝ) (s : ExtSimplex l) : P.line M (τ, s, 0) =
    Fin.snoc (α := fun _ ↦ ℝ) (P.across (τ, s) • M.dir s.1) (P.climb (τ, s)) := by
  have h0 : turnAtClock (P.clock (τ, s)) 0 = 0 :=
    turnAtClock_of_le (P.clock_mem _) (abs_nonneg _)
  have hv : climbWeight (P.weight (τ, s)) (P.clock (τ, s)) 0 =
      P.weight (τ, s) * P.clock (τ, s) := by
    rw [climbWeight, Icc.coe_zero, sub_zero, add_zero, max_add_min, zero_add]
  have hN := (P.scale_pos (τ, s)).ne'
  funext i
  simp only [line, direction, h0, hv, M.turn_zero, Pi.smul_apply, Pi.add_apply, startVector,
    smul_eq_mul, Icc.coe_zero, acrossWeight, P.climb_eq, zero_div, sub_zero,
    max_eq_right (zero_le_one' ℝ)]
  cases i using Fin.lastCases with
  | cast i =>
    simp only [Fin.snoc_castSucc, Pi.single_apply, Fin.castSucc_ne_last, if_false, mul_zero,
      Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  | last =>
    simp only [Fin.snoc_last, Pi.single_eq_same, mul_zero, mul_one, zero_add, add_zero,
      one_mul]

/-- **They end at the upward vector.** -/
theorem line_one (τ : ℝ) (s : ExtSimplex l) : P.line M (τ, s, 1) = Pi.single (Fin.last k) 1 := by
  have hm := P.clock_mem (τ, s)
  have h1 : turnAtClock (P.clock (τ, s)) 1 = 1 :=
    projIcc_of_right_le zero_le_one (by rw [Icc.coe_one, div_self (by linarith)])
  obtain ⟨hh, hv⟩ := P.weights_of_le (q := (τ, s)) (t := 1) (hm.trans (by norm_num))
  simp [line, direction, h1, hh, hv, M.turn_one]

end PlanarTurning

end TangleGeneral.DimensionOne
