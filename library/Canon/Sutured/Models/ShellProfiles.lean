/-
The profiles in the axial coordinate that the fields of the shell are made of.
-/
import Canon.Sutured.Models.BallField

/-!
# Profiles for the fields of the shell

Functions of the axial coordinate `z ∈ [-1, 1]` of a point of the shell: the rate `push` of the
motion between the two spheres outside the bands, the twist `turn` inside them, and the weight
`capWeight` that is zero where the twist lives and one on the caps.

## Main definitions

* `Sutured.Shell.edge`: the height `1 / √2` of the edges of the bands.
* `Sutured.Shell.push`, `Sutured.Shell.turn`, `Sutured.Shell.capWeight`: the profiles.
* `Sutured.Shell.sideTwist`: the rate of the twist that varies along the equator.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Sutured.Shell

open Sutured.Test (exists_deriv_expNegInvGlue strictMonoOn_expNegInvGlue)

/-- The height of the upper edges of the bands. -/
def edge : ℝ := (Real.sqrt 2)⁻¹

theorem edge_pos : 0 < edge := by unfold edge; positivity

theorem edge_sq : edge ^ 2 = 1 / 2 := by
  rw [edge, inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem half_lt_edge : 1 / 2 < edge := by nlinarith [edge_sq, edge_pos]

theorem edge_lt : edge < 9 / 10 := by nlinarith [edge_sq, edge_pos]

/-- The symmetry of the smooth transition. -/
theorem smoothTransition_symm (x : ℝ) :
    Real.smoothTransition (1 - x) = 1 - Real.smoothTransition x := by
  have h := (Real.smoothTransition.pos_denom x).ne'
  simp only [Real.smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1 - x)), eq_sub_iff_add_eq, ← add_div, add_comm, div_self h]

/-- The rate of the motion between the spheres: odd, zero on the bands, of the sign of `z` beyond
them, and of absolute value one near the poles. -/
def push (z : ℝ) : ℝ :=
  Real.smoothTransition ((z - edge) / (9 / 10 - edge)) -
    Real.smoothTransition ((-z - edge) / (9 / 10 - edge))

theorem contDiff_push : ContDiff ℝ ∞ push :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).sub
    (Real.smoothTransition.contDiff.comp ((contDiff_id.neg.sub contDiff_const).div_const _))

theorem push_neg (z : ℝ) : push (-z) = -push z := by
  simp only [push, neg_neg]
  ring

theorem push_of_abs_le {z : ℝ} (hz : |z| ≤ edge) : push z = 0 := by
  have h := abs_le.1 hz
  have hd : 0 < 9 / 10 - edge := by linarith [edge_lt]
  rw [push, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le),
    sub_zero]

theorem push_of_le {z : ℝ} (hz : 9 / 10 ≤ z) : push z = 1 := by
  have hd : 0 < 9 / 10 - edge := by linarith [edge_lt]
  rw [push, Real.smoothTransition.one_of_one_le ((one_le_div hd).2 (by linarith)),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith [edge_pos]) hd.le), sub_zero]

theorem push_of_le_neg {z : ℝ} (hz : z ≤ -(9 / 10)) : push z = -1 := by
  rw [← neg_neg z, push_neg, push_of_le (by linarith)]

theorem push_pos {z : ℝ} (hz : edge < z) : 0 < push z := by
  have hd : 0 < 9 / 10 - edge := by linarith [edge_lt]
  rw [push, Real.smoothTransition.zero_of_nonpos (x := (-z - edge) / _)
    (div_nonpos_of_nonpos_of_nonneg (by linarith [edge_pos]) hd.le), sub_zero]
  exact Real.smoothTransition.pos_of_pos (div_pos (by linarith) hd)

theorem push_neg_of_lt {z : ℝ} (hz : z < -edge) : push z < 0 := by
  have := push_pos (z := -z) (by linarith)
  rw [push_neg] at this
  linarith

theorem push_nonpos {z : ℝ} (hz : z ≤ 0) : push z ≤ 0 := by
  rcases lt_or_ge z (-edge) with h | h
  · exact (push_neg_of_lt h).le
  · exact (push_of_abs_le (abs_le.2 ⟨h, by linarith [edge_pos]⟩)).le

theorem abs_push_le (z : ℝ) : |push z| ≤ 1 := by
  rw [push, abs_le]
  constructor <;> linarith [Real.smoothTransition.le_one ((z - edge) / (9 / 10 - edge)),
    Real.smoothTransition.le_one ((-z - edge) / (9 / 10 - edge)),
    Real.smoothTransition.nonneg ((z - edge) / (9 / 10 - edge)),
    Real.smoothTransition.nonneg ((-z - edge) / (9 / 10 - edge))]

/-- The twist: odd, from `-1` below `-1/2` to `1` above `1/2`. -/
def turn (z : ℝ) : ℝ := 2 * Real.smoothTransition (z + 1 / 2) - 1

theorem contDiff_turn : ContDiff ℝ ∞ turn :=
  (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const))).sub
    contDiff_const

theorem turn_neg (z : ℝ) : turn (-z) = -turn z := by
  rw [turn, turn, show -z + 1 / 2 = 1 - (z + 1 / 2) by ring, smoothTransition_symm]
  ring

theorem turn_zero : turn 0 = 0 := by
  have := turn_neg 0
  rw [neg_zero] at this
  linarith

theorem turn_of_half_le {z : ℝ} (hz : 1 / 2 ≤ z) : turn z = 1 := by
  rw [turn, Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem turn_of_le_neg_half {z : ℝ} (hz : z ≤ -(1 / 2)) : turn z = -1 := by
  rw [turn, Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem abs_turn_le (z : ℝ) : |turn z| ≤ 1 := by
  rw [turn, abs_le]
  constructor <;> linarith [Real.smoothTransition.le_one (z + 1 / 2),
    Real.smoothTransition.nonneg (z + 1 / 2)]

theorem contDiff_deriv_turn : ContDiff ℝ ∞ (deriv turn) :=
  (contDiff_infty_iff_deriv.1 contDiff_turn).2

theorem deriv_turn_eq_zero {z : ℝ} (hz : 1 / 2 ≤ |z|) : deriv turn z = 0 := by
  rcases le_abs'.1 hz with h | h
  · refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [turn_of_le_neg_half h]
    exact (abs_le.1 (abs_turn_le y)).1
  · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun y => ?_)
    rw [turn_of_half_le h]
    exact (abs_le.1 (abs_turn_le y)).2

theorem deriv_turn_neg (z : ℝ) : deriv turn (-z) = deriv turn z := by
  have h : deriv (fun w => turn (-w)) z = -deriv turn (-z) := deriv_comp_neg turn z
  have h' : deriv (fun w => turn (-w)) z = -deriv turn z := by
    rw [show (fun w => turn (-w)) = fun w => -turn w from funext turn_neg, deriv.fun_neg]
  linarith

/-- The rate of the twist that varies along the equator. -/
def sideTwist (z : ℝ) : ℝ := deriv turn z * Real.sqrt (1 - z ^ 2)

theorem contDiff_sideTwist : ContDiff ℝ ∞ sideTwist := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases lt_or_ge |z| (9 / 10) with h | h
  · have h2 : z ^ 2 < 1 := by nlinarith [abs_nonneg z, sq_abs z]
    exact contDiff_deriv_turn.contDiffAt.mul
      ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (by simp only [id_eq]; linarith))
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
      (show (1 / 2 : ℝ) < |z| by linarith)] with y hy
    simp [sideTwist, deriv_turn_eq_zero (le_of_lt hy)]

theorem sideTwist_eq_zero {z : ℝ} (hz : 1 / 2 ≤ |z|) : sideTwist z = 0 := by
  simp [sideTwist, deriv_turn_eq_zero hz]

theorem sideTwist_neg (z : ℝ) : sideTwist (-z) = sideTwist z := by
  simp [sideTwist, deriv_turn_neg]

/-- The weight that is zero where the twist lives and one on the caps. -/
def capWeight (z : ℝ) : ℝ := Real.smoothTransition (4 * z ^ 2 - 1)

theorem contDiff_capWeight : ContDiff ℝ ∞ capWeight :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_id.pow 2)).sub contDiff_const)

theorem capWeight_nonneg (z : ℝ) : 0 ≤ capWeight z := Real.smoothTransition.nonneg _

theorem capWeight_le_one (z : ℝ) : capWeight z ≤ 1 := Real.smoothTransition.le_one _

theorem capWeight_of_edge_le {z : ℝ} (hz : edge ≤ |z|) : capWeight z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  nlinarith [edge_sq, sq_abs z, edge_pos]

theorem capWeight_of_abs_le_half {z : ℝ} (hz : |z| ≤ 1 / 2) : capWeight z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  nlinarith [sq_abs z, abs_nonneg z]

theorem capWeight_eq_one {z : ℝ} (hz : capWeight z = 1) : edge ≤ |z| := by
  by_contra h
  push Not at h
  refine (Real.smoothTransition.lt_one_of_lt_one (?_ : 4 * z ^ 2 - 1 < 1)).ne hz
  nlinarith [edge_sq, sq_abs z, abs_nonneg z]

theorem mul_deriv_capWeight_nonneg (z : ℝ) : 0 ≤ z * deriv capWeight z := by
  have h : HasDerivAt capWeight (deriv Real.smoothTransition (4 * z ^ 2 - 1) * (8 * z)) z := by
    refine HasDerivAt.comp z ?_ ?_
    · exact ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt
    · exact (((hasDerivAt_pow 2 z).const_mul 4).sub_const 1).congr_deriv (by ring)
  rw [h.deriv]
  nlinarith [Real.smoothTransition.monotone.deriv_nonneg (x := 4 * z ^ 2 - 1), sq_nonneg z]

/-- Above a positive height the bump of the upper side exceeds that of the lower one. -/
theorem bump_lt {z : ℝ} (hz : 0 < z) :
    expNegInvGlue (edge - z) < expNegInvGlue (edge + z) :=
  strictMonoOn_expNegInvGlue (by linarith [edge_pos]) (by linarith)

theorem deriv_bump_nonneg (x : ℝ) : 0 ≤ deriv expNegInvGlue x := by
  obtain ⟨d, hd, h0, -, -⟩ := exists_deriv_expNegInvGlue x
  rwa [hd.deriv]

theorem deriv_bump_pos {x : ℝ} (hx : 0 < x) : 0 < deriv expNegInvGlue x := by
  obtain ⟨d, hd, -, h0, -⟩ := exists_deriv_expNegInvGlue x
  rw [hd.deriv]
  exact h0 hx

end Sutured.Shell
