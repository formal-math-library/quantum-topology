/-
Profiles and twists for the fields of the holed shell.
-/
import Canon.Sutured.Models.ShellProfiles

/-!
# Profiles for the fields of the holed shell

The twists of the fields of the holed shell live at axial coordinates between `1/4` and `1/2` in
absolute value, so that near the equator these fields are vertical.  A `Twist` says how much one
side is twisted: an affine function of the longitude around the axis and a linear one around the
hole; a `Twists` has one for each side.

## Main definitions

* `Sutured.HoledShell.flatTurn`, `Sutured.HoledShell.flatSideTwist`: the profiles.
* `Sutured.HoledShell.Twist`, `Sutured.HoledShell.Twists`: the parameters.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Sutured.HoledShell

/-- Odd, zero on `[-1/4, 1/4]` and `±1` from `±1/2` on. -/
def flatTurn (z : ℝ) : ℝ :=
  Real.smoothTransition (4 * z - 1) - Real.smoothTransition (-(4 * z) - 1)

theorem contDiff_flatTurn : ContDiff ℝ ∞ flatTurn :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).neg.sub contDiff_const))

theorem flatTurn_neg (z : ℝ) : flatTurn (-z) = -flatTurn z := by
  simp [flatTurn]

theorem flatTurn_of_abs_le {z : ℝ} (hz : |z| ≤ 1 / 4) : flatTurn z = 0 := by
  have h := abs_le.1 hz
  rw [flatTurn, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

theorem flatTurn_of_le_neg_half {z : ℝ} (hz : z ≤ -(1 / 2)) : flatTurn z = -1 := by
  rw [flatTurn, Real.smoothTransition.zero_of_nonpos (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), zero_sub]

theorem abs_flatTurn_le (z : ℝ) : |flatTurn z| ≤ 1 := by
  rw [flatTurn, abs_le]
  constructor <;> linarith [Real.smoothTransition.le_one (4 * z - 1),
    Real.smoothTransition.nonneg (4 * z - 1), Real.smoothTransition.le_one (-(4 * z) - 1),
    Real.smoothTransition.nonneg (-(4 * z) - 1)]

theorem contDiff_deriv_flatTurn : ContDiff ℝ ∞ (deriv flatTurn) :=
  (contDiff_infty_iff_deriv.1 contDiff_flatTurn).2

theorem deriv_flatTurn_neg (z : ℝ) : deriv flatTurn (-z) = deriv flatTurn z := by
  have h : deriv (fun w => flatTurn (-w)) z = -deriv flatTurn (-z) := deriv_comp_neg flatTurn z
  have h' : deriv (fun w => flatTurn (-w)) z = -deriv flatTurn z := by
    rw [show (fun w => flatTurn (-w)) = fun w => -flatTurn w from funext flatTurn_neg,
      deriv.fun_neg]
  linarith

theorem deriv_flatTurn_of_half_le {z : ℝ} (hz : 1 / 2 ≤ |z|) : deriv flatTurn z = 0 := by
  rcases le_abs'.1 hz with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [flatTurn_of_le_neg_half h]
    exact (abs_le.1 (abs_flatTurn_le y)).1
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    have h1 : flatTurn z = 1 := by
      rw [← neg_neg z, flatTurn_neg, flatTurn_of_le_neg_half (neg_le_neg h), neg_neg]
    rw [h1]
    exact (abs_le.1 (abs_flatTurn_le y)).2

theorem deriv_flatTurn_of_abs_lt {z : ℝ} (hz : |z| < 1 / 4) : deriv flatTurn z = 0 := by
  have h : flatTurn =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hz] with y hy
    exact flatTurn_of_abs_le (le_of_lt hy)
  rw [h.deriv_eq, deriv_const]

/-- The derivative of `flatTurn` times the sine of the colatitude. -/
def flatSideTwist (z : ℝ) : ℝ := deriv flatTurn z * Real.sqrt (1 - z ^ 2)

theorem contDiff_flatSideTwist : ContDiff ℝ ∞ flatSideTwist := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_or_ge |z| (9 / 10) with h | h
  · have h2 : z ^ 2 < 1 := by nlinarith [abs_nonneg z, sq_abs z]
    exact contDiff_deriv_flatTurn.contDiffAt.mul
      ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by simp only [id_eq]; linarith))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
      (show (1 / 2 : ℝ) < |z| by linarith)] with y hy
    simp [flatSideTwist, deriv_flatTurn_of_half_le (le_of_lt hy)]

theorem flatSideTwist_neg (z : ℝ) : flatSideTwist (-z) = flatSideTwist z := by
  simp [flatSideTwist, deriv_flatTurn_neg]

theorem flatSideTwist_of_half_le {z : ℝ} (hz : 1 / 2 ≤ |z|) : flatSideTwist z = 0 := by
  simp [flatSideTwist, deriv_flatTurn_of_half_le hz]

theorem flatSideTwist_of_abs_lt {z : ℝ} (hz : |z| < 1 / 4) : flatSideTwist z = 0 := by
  simp [flatSideTwist, deriv_flatTurn_of_abs_lt hz]

/-- The twist of one side: around the axis `slope * cos θ + const`, around the hole `small` times
the cosine of the angle there. -/
structure Twist where
  /-- The slope around the axis. -/
  slope : ℝ
  /-- The constant around the axis. -/
  const : ℝ
  /-- The slope around the hole. -/
  small : ℝ

/-- The opposite twist. -/
def Twist.reverse (T : Twist) : Twist := ⟨-T.slope, -T.const, -T.small⟩

/-- A twist for each side. -/
structure Twists where
  /-- The twist below the equator. -/
  lower : Twist
  /-- The twist above the equator. -/
  upper : Twist

/-- The twist at the height `z`. -/
def Twists.at (P : Twists) (z : ℝ) : Twist := if z < 0 then P.lower else P.upper

/-- The twists of the reflected field, run backwards. -/
def Twists.flip (P : Twists) : Twists := ⟨P.upper.reverse, P.lower.reverse⟩

theorem Twists.flip_flip (P : Twists) : P.flip.flip = P := by
  simp [Twists.flip, Twist.reverse]

theorem Twists.at_neg (P : Twists) {z : ℝ} (hz : z ≠ 0) :
    P.flip.at (-z) = (P.at z).reverse := by
  rcases lt_or_gt_of_ne hz with h | h
  · simp [Twists.at, Twists.flip, h, not_lt.2 h.le]
  · simp [Twists.at, Twists.flip, h, not_lt.2 h.le]

/-- A smooth function of the twist and of further variables, zero while the height is small,
is smooth when the twist is that of the side of the height. -/
theorem contDiffAt_twists {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (P : Twists)
    {z : E → ℝ} {F : Twist → E → ℝ} {x : E} (hz : ContDiffAt ℝ ∞ z x)
    (hF : ∀ T, ContDiffAt ℝ ∞ (F T) x) (h0 : ∀ T y, |z y| < 1 / 4 → F T y = 0) :
    ContDiffAt ℝ ∞ (fun y => F (P.at (z y)) y) x := by
  rcases lt_trichotomy (z x) 0 with h | h | h
  · refine (hF P.lower).congr_of_eventuallyEq ?_
    filter_upwards [hz.continuousAt.eventually_lt continuousAt_const h] with y hy
    rw [Twists.at, if_pos hy]
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hz.continuousAt.abs.eventually_lt continuousAt_const
      (show |z x| < 1 / 4 by rw [h]; norm_num)] with y hy
    exact h0 _ _ hy
  · refine (hF P.upper).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hz.continuousAt h] with y hy
    rw [Twists.at, if_neg (not_lt.2 hy.le)]

end Sutured.HoledShell
