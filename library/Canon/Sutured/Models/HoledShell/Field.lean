/-
Fields on the shell that are vertical near a point of the equator outside a small ball.
-/
import Canon.Sutured.Models.HoledShell.Chart
import Canon.Sutured.Models.HoledShell.Profiles
import Canon.Sutured.Models.ShellField

/-!
# The fields of the holed shell in space

Outside the chart ball the direction of a point moves along its meridian and the level moves as
on the shell, twisted only where the axial coordinate is between `1/4` and `1/2` in absolute
value.  In the chart the field is vertical outside the ball of radius two; nearer the centre it
moves the direction from the centre along the meridians, and the logarithm of the distance from
the centre away from zero above and towards zero below, with a twist near zero.

## Main definitions

* `Sutured.HoledShell.chartField`: the field in the coordinates.
* `Sutured.HoledShell.spaceField`: the field in space.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold

noncomputable section

namespace Sutured.HoledShell

open Shell (Space level axial dirCoord push)

/-- The twist of the level at a point. -/
def twistTerm (T : Twist) (x : Space) : ℝ :=
  T.slope * dirCoord 0 x * flatSideTwist (axial x) +
    T.const * deriv flatTurn (axial x) * (1 - axial x ^ 2)

theorem twistTerm_eq_zero {T : Twist} {x : Space}
    (h : |axial x| < 1 / 4 ∨ 1 / 2 ≤ |axial x|) : twistTerm T x = 0 := by
  rcases h with h | h
  · simp [twistTerm, flatSideTwist_of_abs_lt h, deriv_flatTurn_of_abs_lt h]
  · simp [twistTerm, flatSideTwist_of_half_le h, deriv_flatTurn_of_half_le h]

/-- The rate at which the level moves outside the chart ball. -/
def levelSpeed (P : Twists) (x : Space) : ℝ :=
  level x * push (axial x) + (1 - level x ^ 2) * twistTerm (P.at (axial x)) x

/-- The field that moves the direction along the meridians and the level at the rate `S`. -/
def meridian (S : ℝ) (x : Space) : Space :=
  ‖x‖ • EuclideanSpace.single 2 1 + (S / (2 * ‖x‖ ^ 2) - axial x) • x

theorem meridian_apply (S : ℝ) (x : Space) (i : Fin 3) :
    meridian S x i =
      ‖x‖ * (if i = 2 then 1 else 0) + (S / (2 * ‖x‖ ^ 2) - axial x) * x i := by
  simp [meridian, PiLp.single_apply]

theorem inner_meridian (S : ℝ) {x : Space} (hx : x ≠ 0) : ⟪x, meridian S x⟫ = S / 2 := by
  have h := norm_ne_zero_iff.2 hx
  simp only [meridian, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_right, axial, dirCoord, one_mul, conj_trivial]
  field_simp
  ring

theorem contDiffAt_levelSpeed (P : Twists) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (levelSpeed P) x := by
  have hz := Shell.contDiffAt_axial hx
  have hl : ContDiffAt ℝ ∞ level x := Shell.contDiff_level.contDiffAt
  refine (hl.mul (Shell.contDiff_push.contDiffAt.comp x hz)).add
    ((contDiffAt_const.sub (hl.pow 2)).mul ?_)
  exact contDiffAt_twists P hz
    (fun T => ((contDiffAt_const.mul (Shell.contDiffAt_dirCoord 0 hx)).mul
      (contDiff_flatSideTwist.contDiffAt.comp x hz)).add
        ((contDiffAt_const.mul (contDiff_deriv_flatTurn.contDiffAt.comp x hz)).mul
          (contDiffAt_const.sub (hz.pow 2))))
    fun T y hy => twistTerm_eq_zero (Or.inl hy)

theorem contDiffAt_meridian (P : Twists) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun x => meridian (levelSpeed P x) x) x :=
  ((contDiffAt_norm ℝ hx).smul contDiffAt_const).add
    ((((contDiffAt_levelSpeed P hx).div
        (contDiffAt_const.mul ((contDiffAt_norm ℝ hx).pow 2))
        (mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hx)))).sub
      (Shell.contDiffAt_axial hx)).smul contDiffAt_id)

/-! ### The field in the chart -/

/-- The cosine of the colatitude of a point of the coordinate space. -/
def polar (y : Space) : ℝ := y 2 / ‖y‖

/-- The cosine of the angle of a point of the coordinate space around its vertical axis, times
the sine of its colatitude. -/
def lateral (y : Space) : ℝ := y 0 / ‖y‖

/-- One near the hole and the two zeros, zero where the field is vertical. -/
def blend (s : ℝ) : ℝ := Real.smoothTransition ((s - 8 / 5) * (10 / 3))

/-- Zero near the centre, one from the radius `9/20` on. -/
def core (s : ℝ) : ℝ := Real.smoothTransition ((s - 1 / 4) * 5)

/-- One for `|l| ≤ 3/10`, zero for `|l| ≥ 9/20`. -/
def twistBump (l : ℝ) : ℝ := Real.smoothTransition ((81 / 400 - l ^ 2) * (80 / 9))

theorem blend_nonneg (s : ℝ) : 0 ≤ blend s := Real.smoothTransition.nonneg _

theorem blend_le_one (s : ℝ) : blend s ≤ 1 := Real.smoothTransition.le_one _

theorem blend_of_le {s : ℝ} (hs : s ≤ 8 / 5) : blend s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem blend_of_ge {s : ℝ} (hs : 19 / 10 ≤ s) : blend s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem core_of_le {s : ℝ} (hs : s ≤ 1 / 4) : core s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem core_of_ge {s : ℝ} (hs : 9 / 20 ≤ s) : core s = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem twistBump_of_abs_le {l : ℝ} (hl : |l| ≤ 3 / 10) : twistBump l = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith [sq_abs l, abs_nonneg l])

theorem twistBump_of_le_abs {l : ℝ} (hl : 9 / 20 ≤ |l|) : twistBump l = 0 :=
  Real.smoothTransition.zero_of_nonpos (by nlinarith [sq_abs l, abs_nonneg l])

/-- The twist around the hole. -/
def smallTwist (T : Twist) (y : Space) : ℝ := T.small * lateral y * flatSideTwist (polar y)

/-- The rate at which the logarithm of the distance from the centre moves near it. -/
def logSpeed (P : Twists) (y : Space) : ℝ :=
  Real.log ‖y‖ * push (polar y) +
    twistBump (Real.log ‖y‖) * smallTwist (P.at (polar y)) y

/-- The vertical speed outside the ball. -/
def verticalSpeed (y : Space) : ℝ := 10 * (1 - (y 2 / 10) ^ 2)

/-- The speed of the direction from the centre, times the distance from it. -/
def turnSpeed (y : Space) : ℝ :=
  (1 - blend ‖y‖) * ‖y‖ + blend ‖y‖ * verticalSpeed y

/-- The rate at which the distance from the centre moves. -/
def radialSpeed (P : Twists) (y : Space) : ℝ :=
  (1 - blend ‖y‖) * (‖y‖ * logSpeed P y) + blend ‖y‖ * (verticalSpeed y * polar y)

/-- The field near the centre that moves direction and distance at these speeds. -/
def centralField (P : Twists) (y : Space) : Space :=
  turnSpeed y • (EuclideanSpace.single 2 1 - polar y • (‖y‖⁻¹ • y)) +
    radialSpeed P y • (‖y‖⁻¹ • y)

/-- What is added to the vertical field in the chart. -/
def chartChange (P : Twists) (y : Space) : Space :=
  core ‖y‖ • (centralField P y - verticalSpeed y • EuclideanSpace.single 2 1)

/-- The field in the coordinates. -/
def chartField (P : Twists) (y : Space) : Space :=
  verticalSpeed y • EuclideanSpace.single 2 1 + chartChange P y

theorem chartField_of_ge (P : Twists) {y : Space} (hy : 9 / 20 ≤ ‖y‖) :
    chartField P y = centralField P y := by
  rw [chartField, chartChange, core_of_ge hy, one_smul, add_sub_cancel]

theorem chartChange_of_far (P : Twists) {y : Space} (hy : 19 / 10 ≤ ‖y‖) :
    chartChange P y = 0 := by
  have h : centralField P y = verticalSpeed y • EuclideanSpace.single 2 1 := by
    simp only [centralField, turnSpeed, radialSpeed, blend_of_ge hy, sub_self, zero_mul, one_mul,
      zero_add]
    module
  rw [chartChange, h, sub_self, smul_zero]

theorem contDiff_chartChange (P : Twists) : ContDiff ℝ ∞ (chartChange P) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y = 0
  · subst hy
    refine (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Space) (show (0 : ℝ) < 1 / 4 by norm_num)] with z hz
    rw [chartChange, core_of_le (le_of_lt (mem_ball_zero_iff.1 hz)), zero_smul]
  have hn : ContDiffAt ℝ ∞ (fun z : Space => ‖z‖) y := contDiffAt_norm ℝ hy
  have hn0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hc : ∀ i : Fin 3, ContDiffAt ℝ ∞ (fun z : Space => z i) y := fun i =>
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt
  have hp : ContDiffAt ℝ ∞ polar y := (hc 2).div hn hn0
  have hq : ContDiffAt ℝ ∞ lateral y := (hc 0).div hn hn0
  have hb : ∀ {f : Space → ℝ}, ContDiffAt ℝ ∞ f y →
      ContDiffAt ℝ ∞ (fun z => Real.smoothTransition (f z)) y := fun hf =>
    Real.smoothTransition.contDiff.contDiffAt.comp y hf
  have hblend : ContDiffAt ℝ ∞ (fun z : Space => blend ‖z‖) y :=
    hb ((hn.sub contDiffAt_const).mul contDiffAt_const)
  have hcore : ContDiffAt ℝ ∞ (fun z : Space => core ‖z‖) y :=
    hb ((hn.sub contDiffAt_const).mul contDiffAt_const)
  have hlog : ContDiffAt ℝ ∞ (fun z : Space => Real.log ‖z‖) y := hn.log hn0
  have hbump : ContDiffAt ℝ ∞ (fun z : Space => twistBump (Real.log ‖z‖)) y :=
    hb ((contDiffAt_const.sub (hlog.pow 2)).mul contDiffAt_const)
  have hls : ContDiffAt ℝ ∞ (logSpeed P) y := by
    refine (hlog.mul (Shell.contDiff_push.contDiffAt.comp y hp)).add (hbump.mul ?_)
    exact contDiffAt_twists P hp
      (fun T => (contDiffAt_const.mul hq).mul (contDiff_flatSideTwist.contDiffAt.comp y hp))
      fun T z hz => by simp [smallTwist, flatSideTwist_of_abs_lt hz]
  have hv : ContDiffAt ℝ ∞ verticalSpeed y :=
    contDiffAt_const.mul (contDiffAt_const.sub (((hc 2).div_const _).pow 2))
  have hA : ContDiffAt ℝ ∞ turnSpeed y :=
    ((contDiffAt_const.sub hblend).mul hn).add (hblend.mul hv)
  have hB : ContDiffAt ℝ ∞ (radialSpeed P) y :=
    ((contDiffAt_const.sub hblend).mul (hn.mul hls)).add (hblend.mul (hv.mul hp))
  have hu : ContDiffAt ℝ ∞ (fun z : Space => ‖z‖⁻¹ • z) y := (hn.inv hn0).smul contDiffAt_id
  exact hcore.smul (((hA.smul (contDiffAt_const.sub (hp.smul hu))).add (hB.smul hu)).sub
    (hv.smul contDiffAt_const))

/-! ### The field in space -/

/-- The change of the field as a function of the coordinates of space. -/
def pushedChange (P : Twists) (y : Space) : Space := fderiv ℝ point y (chartChange P y)

theorem pushedChange_of_far (P : Twists) {y : Space} (hy : 2 ≤ ‖y‖) : pushedChange P y = 0 := by
  rw [pushedChange, chartChange_of_far P (by linarith), map_zero]

theorem contDiff_pushedChange (P : Twists) : ContDiff ℝ ∞ (pushedChange P) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : y ∈ box
  · exact ((contDiffAt_point hy).fderiv_right (m := ∞) (by simp)).clm_apply
      (contDiff_chartChange P).contDiffAt
  · refine (contDiffAt_const (c := (0 : Space))).congr_of_eventuallyEq ?_
    have h3 : 3 ≤ ‖y‖ := le_of_lt (not_le.1 fun h =>
      hy (closedBall_subset_box (mem_closedBall_zero_iff.2 h)))
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show (2 : ℝ) < ‖y‖ by linarith)] with z hz
    exact pushedChange_of_far P (le_of_lt hz)

/-- The field in space. -/
def spaceField (P : Twists) (x : Space) : Space :=
  meridian (levelSpeed P x) x + extend (pushedChange P) 0 x

theorem contDiffAt_spaceField (P : Twists) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (spaceField P) x :=
  (contDiffAt_meridian P hx).add
    (contDiffAt_extend (fun _ h => pushedChange_of_far P h) x
      fun _ => (contDiff_pushedChange P).contDiffAt)

theorem levelSpeed_eq_zero (P : Twists) {x : Space} (h : |axial x| < 1 / 4) :
    levelSpeed P x = 0 := by
  rw [levelSpeed, twistTerm_eq_zero (Or.inl h),
    Shell.push_of_abs_le (by linarith [Shell.half_lt_edge]), mul_zero, mul_zero, add_zero]

/-- Near the equator the field is the image of the field of the coordinates. -/
theorem spaceField_point (P : Twists) {y : Space} (hy : y ∈ box) (hy2 : |y 2| < 5 / 2) :
    spaceField P (point y) = fderiv ℝ point y (chartField P y) := by
  have hz : |axial (point y)| < 1 / 4 := by
    rw [axial_point hy, abs_div, abs_of_pos (show (0 : ℝ) < 10 by norm_num)]
    linarith
  rw [spaceField, extend_point (fun _ h => pushedChange_of_far P h) hy, levelSpeed_eq_zero P hz,
    chartField, map_add, map_smul, verticalSpeed, fderiv_point_vertical hy]
  simp [meridian, pushedChange, sub_eq_add_neg]

/-- Off the ball of radius two of the chart only the meridian field is left. -/
theorem spaceField_of_far (P : Twists) {x : Space} (h : x ∈ domain → 19 / 10 ≤ ‖coord x‖) :
    spaceField P x = meridian (levelSpeed P x) x := by
  rw [spaceField, add_eq_left]
  by_cases hx : x ∈ domain
  · rw [extend_of_mem (fun _ h => pushedChange_of_far P h) hx, pushedChange,
      chartChange_of_far P (h hx), map_zero]
  · exact extend_eq_of_far (fun _ h => pushedChange_of_far P h) fun h => absurd h hx

theorem spaceField_of_axial (P : Twists) {x : Space} (h : 1 / 5 ≤ |axial x|) :
    spaceField P x = meridian (levelSpeed P x) x :=
  spaceField_of_far P fun hx => by
    have h2 : |coord x 2| ≤ ‖coord x‖ := PiLp.norm_apply_le (coord x) 2
    rw [show coord x 2 = 10 * axial x by simp [coord], abs_mul,
      abs_of_pos (show (0 : ℝ) < 10 by norm_num)] at h2
    linarith

section Along

variable {S : ℝ} {c : ℝ → Space} {t : ℝ} {s : Set ℝ}

theorem hasDerivWithinAt_level (hc : HasDerivWithinAt c (meridian S (c t)) s t)
    (h0 : c t ≠ 0) : HasDerivWithinAt (fun r => level (c r)) S s t := by
  refine (hc.norm_sq.sub_const 2).congr_deriv ?_
  rw [inner_meridian S h0]
  ring

theorem hasDerivWithinAt_dirCoord (hc : HasDerivWithinAt c (meridian S (c t)) s t)
    (h0 : c t ≠ 0) (i : Fin 3) :
    HasDerivWithinAt (fun r => dirCoord i (c r))
      ((if i = 2 then 1 else 0) - axial (c t) * dirCoord i (c t)) s t := by
  have hn := norm_ne_zero_iff.2 h0
  have h1 : HasDerivWithinAt (fun r => c r i) (meridian S (c t) i) s t :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hc
  have h2 : HasDerivWithinAt (fun r => ‖c r‖) (S / (2 * ‖c t‖)) s t := by
    have h := hc.norm_sq.sqrt (pow_ne_zero _ hn)
    simp only [Real.sqrt_sq (norm_nonneg _), inner_meridian S h0] at h
    exact h.congr_deriv (by ring)
  refine (h1.div h2 hn).congr_deriv ?_
  rw [meridian_apply]
  simp only [dirCoord, axial]
  field_simp
  ring

end Along

/-- Along a curve moving with the central field the distance from the centre moves at the radial
speed and the coordinates of the direction at the turning speed over that distance. -/
theorem hasDerivWithinAt_central {P : Twists} {c : ℝ → Space} {t : ℝ} {s : Set ℝ}
    (hc : HasDerivWithinAt c (centralField P (c t)) s t) (h0 : c t ≠ 0) :
    HasDerivWithinAt (fun r => ‖c r‖) (radialSpeed P (c t)) s t ∧
      ∀ i, HasDerivWithinAt (fun r => c r i / ‖c r‖)
        (turnSpeed (c t) / ‖c t‖ *
          ((if i = 2 then 1 else 0) - polar (c t) * (c t i / ‖c t‖))) s t := by
  have hn := norm_ne_zero_iff.2 h0
  have h2 : HasDerivWithinAt (fun r => ‖c r‖) (radialSpeed P (c t)) s t := by
    have h := hc.norm_sq.sqrt (pow_ne_zero _ hn)
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_deriv ?_
    simp only [centralField, inner_add_right, real_inner_smul_right, inner_sub_right,
      real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, conj_trivial, one_mul, polar]
    field_simp
    ring
  refine ⟨h2, fun i => ?_⟩
  have h1 : HasDerivWithinAt (fun r => c r i) (centralField P (c t) i) s t :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hc
  refine (h1.div h2 hn).congr_deriv ?_
  simp [centralField, polar, PiLp.single_apply]
  field_simp
  ring

end Sutured.HoledShell
