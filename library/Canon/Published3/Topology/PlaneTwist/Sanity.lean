/-
Tests for the twists of the plane.
-/
import Canon.Lemmas.Surface.AnnulusTwist
import Canon.Published3.Topology.PlaneTwist

/-!
# Tests for the twists of the plane

A twist keeps the distance from its centre.  For every annulus and every integer `n` there is a
twist that turns the annulus `n` times and fixes the points outside a neighbourhood of it.  In polar
coordinates a twist is the twist of the annulus by which the Dehn twists of surfaces are defined. -/

namespace Published3.PlaneTwistSanity

open scoped Manifold ContDiff

/-- A twist keeps the distance of every point from the centre. -/
theorem norm_stage_sub (c : ℂ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) (z : ℂ) :
    ‖(planeTwist c f hf).stage t z - c‖ = ‖z - c‖ := by
  show ‖c + Complex.exp ((2 * Real.pi * t * f (‖z - c‖ ^ 2) : ℝ) * Complex.I) * (z - c) - c‖ = _
  rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- If each circle turns with its squared radius as speed, then the point `2` makes half a turn in
the time `1 / 8`. -/
theorem stage_id_two : (planeTwist 0 id contDiff_id).stage (1 / 8) 2 = -2 := by
  show (0 : ℂ) + Complex.exp ((2 * Real.pi * (1 / 8) * id (‖(2 : ℂ) - 0‖ ^ 2) : ℝ) * Complex.I) *
    (2 - 0) = -2
  have h : 2 * Real.pi * (1 / 8) * id (‖(2 : ℂ) - 0‖ ^ 2) = Real.pi := by
    rw [sub_zero, Complex.norm_ofNat]
    simp only [id]
    ring
  rw [h, Complex.exp_pi_mul_I]
  ring

/-- If all circles turn with the speed `1`, then the point on the right of the centre is above it
after a quarter of the time: the plane turns anticlockwise. -/
theorem stage_one_quarter (c : ℂ) :
    (planeTwist c (fun _ => 1) contDiff_const).stage (1 / 4) (c + 1) = c + Complex.I := by
  show c + Complex.exp ((2 * Real.pi * (1 / 4) * 1 : ℝ) * Complex.I) * (c + 1 - c) = c + Complex.I
  have h : (2 * Real.pi * (1 / 4) * 1 : ℝ) = Real.pi / 2 := by ring
  rw [h, add_sub_cancel_left, mul_one]
  push_cast
  rw [Complex.exp_pi_div_two_mul_I]

/-- A circle of speed `0` rests, and a circle whose speed is an integer is at its place at the
time `1`. -/
theorem stage_eq_self (c : ℂ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (z : ℂ) :
    (f (‖z - c‖ ^ 2) = 0 → ∀ t, (planeTwist c f hf).stage t z = z) ∧
      ∀ n : ℤ, f (‖z - c‖ ^ 2) = n → (planeTwist c f hf).stage 1 z = z := by
  constructor
  · intro h t
    show c + Complex.exp ((2 * Real.pi * t * f (‖z - c‖ ^ 2) : ℝ) * Complex.I) * (z - c) = z
    simp [h]
  · intro n h
    show c + Complex.exp ((2 * Real.pi * 1 * f (‖z - c‖ ^ 2) : ℝ) * Complex.I) * (z - c) = z
    have h1 : ((2 * Real.pi * 1 * n : ℝ) : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    rw [h, h1, Complex.exp_int_mul_two_pi_mul_I]
    ring

/-- **Turning an annulus.**  For `a < b` and `b' < d` and every integer `n` there is a twist that
fixes the points inside the squared radius `a` and beyond `d` and turns the annulus of the squared
radii from `b` to `b'` as a whole, by `n` turns in the unit of time. -/
theorem exists_planeTwist (c : ℂ) {a b b' d : ℝ} (hab : a < b) (hbd : b' < d) (n : ℤ) :
    ∃ (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f),
      (∀ t z, ‖z - c‖ ^ 2 ≤ a ∨ d ≤ ‖z - c‖ ^ 2 → (planeTwist c f hf).stage t z = z) ∧
        ∀ t z, b ≤ ‖z - c‖ ^ 2 → ‖z - c‖ ^ 2 ≤ b' → (planeTwist c f hf).stage t z =
          c + Complex.exp (2 * Real.pi * (n * t) * Complex.I) * (z - c) := by
  have h1 : 0 < b - a := sub_pos.2 hab
  have h2 : 0 < d - b' := sub_pos.2 hbd
  refine ⟨fun s => n * (Real.smoothTransition ((s - a) / (b - a)) *
      Real.smoothTransition ((d - s) / (d - b'))), contDiff_const.mul
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))),
    fun t z hz => (stage_eq_self c _ z).1 ?_ t, fun t z hz hz' => ?_⟩
  · rcases hz with hz | hz
    · rw [Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) h1.le), zero_mul, mul_zero]
    · rw [Real.smoothTransition.zero_of_nonpos (x := (d - ‖z - c‖ ^ 2) / (d - b'))
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hz) h2.le), mul_zero, mul_zero]
  · show c + Complex.exp ((2 * Real.pi * t * (n *
      (Real.smoothTransition ((‖z - c‖ ^ 2 - a) / (b - a)) *
        Real.smoothTransition ((d - ‖z - c‖ ^ 2) / (d - b')))) : ℝ) * Complex.I) * (z - c) = _
    rw [Real.smoothTransition.one_of_one_le ((one_le_div h1).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div h2).2 (by linarith))]
    push_cast
    ring_nf

/-- **The twist of the annulus.**  In the coordinates `(z, s) ↦ c + √(1 + s) z` of the annulus with
the squared radii from `1` to `2`, a twist with the right speeds is the twist of `Circle × [0, 1]`
by which the Dehn twists of surfaces are defined. -/
theorem stage_eq_annulusTwist (c : ℂ) (t : ℝ) (p : Circle × Set.Icc (0 : ℝ) 1) :
    (planeTwist c (fun s => Surface.AnnulusTwist.profile (s - 1))
        (Surface.AnnulusTwist.contDiff_profile.comp (contDiff_id.sub contDiff_const))).stage t
        (c + √(1 + p.2) * p.1) =
      c + √(1 + (Surface.AnnulusTwist.twist t p).2) * (Surface.AnnulusTwist.twist t p).1 := by
  obtain ⟨z, s, hs⟩ := p
  have h1 : ‖c + √(1 + s) * (z : ℂ) - c‖ ^ 2 - 1 = s := by
    rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by linarith [hs.1])]
    ring
  show c + Complex.exp ((2 * Real.pi * t * Surface.AnnulusTwist.profile
      (‖c + √(1 + s) * (z : ℂ) - c‖ ^ 2 - 1) : ℝ) * Complex.I) * (c + √(1 + s) * (z : ℂ) - c) = _
  rw [h1, Surface.AnnulusTwist.twist_apply]
  show _ = c + √(1 + s) * ((z * Circle.exp (2 * Real.pi * t * Surface.AnnulusTwist.profile s) :
    Circle) : ℂ)
  rw [Circle.coe_mul, Circle.coe_exp]
  ring

end Published3.PlaneTwistSanity
