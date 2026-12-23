/-
The height on the holed shell.
-/
import Canon.Sutured.Models.HoledShell.Field
import Canon.Sutured.Models.HoledShell.Manifold

/-!
# The height on the holed shell

Outside the chart ball the height is that of the shell, a function of the axial coordinate alone
there.  Near the hole it is the same quotient in the cosine of the colatitude about the centre,
with a large summand in the denominator which vanishes on the two caps of the small sphere.  In
between the two are mixed with the weight of the field.  The height increases along all the
fields away from their zeros and the edges of the bands.

## Main definitions

* `Sutured.HoledShell.spaceHeight`, `Sutured.HoledShell.height`.

## Main results

* `Sutured.HoledShell.mfderiv_height_pos`: the height increases.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold

noncomputable section

namespace Sutured.HoledShell

open Shell (Space level axial push bumpDiff capWeight edge)
open Sutured.Test (hasDerivAt_expNegInvGlue)

/-! ### The bumps -/

/-- The two bumps of the height added. -/
def bumpSum (z : ℝ) : ℝ := expNegInvGlue (edge + z) + expNegInvGlue (edge - z)

/-- The derivative of the difference of the bumps. -/
def bumpSlope (z : ℝ) : ℝ := deriv expNegInvGlue (edge + z) + deriv expNegInvGlue (edge - z)

theorem bumpSum_pos (z : ℝ) : 0 < bumpSum z := by
  have h1 := expNegInvGlue.nonneg (edge + z)
  have h2 := expNegInvGlue.nonneg (edge - z)
  rcases le_total z 0 with hz | hz
  · have := expNegInvGlue.pos_of_pos (show 0 < edge - z by linarith [Shell.edge_pos])
    unfold bumpSum; linarith
  · have := expNegInvGlue.pos_of_pos (show 0 < edge + z by linarith [Shell.edge_pos])
    unfold bumpSum; linarith

theorem abs_bumpDiff_le_bumpSum (z : ℝ) : |bumpDiff z| ≤ bumpSum z := by
  have h1 := expNegInvGlue.nonneg (edge + z)
  have h2 := expNegInvGlue.nonneg (edge - z)
  rw [bumpDiff, bumpSum, abs_le]
  constructor <;> linarith

theorem bumpSlope_pos (z : ℝ) : 0 < bumpSlope z := by
  have h1 := Shell.deriv_bump_nonneg (edge + z)
  have h2 := Shell.deriv_bump_nonneg (edge - z)
  rcases le_total z 0 with hz | hz
  · exact add_pos_of_nonneg_of_pos h1 (Shell.deriv_bump_pos (by linarith [Shell.edge_pos]))
  · exact add_pos_of_pos_of_nonneg (Shell.deriv_bump_pos (by linarith [Shell.edge_pos])) h2

theorem hasDerivAt_bump (x : ℝ) : HasDerivAt expNegInvGlue (deriv expNegInvGlue x) x :=
  ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) x).hasDerivAt

theorem hasDerivAt_bumpDiff (z : ℝ) : HasDerivAt bumpDiff (bumpSlope z) z := by
  refine (((hasDerivAt_bump (edge + z)).comp z ((hasDerivAt_id z).const_add edge)).sub
    ((hasDerivAt_bump (edge - z)).comp z ((hasDerivAt_id z).const_sub edge))).congr_deriv ?_
  simp [bumpSlope]

theorem hasDerivAt_bumpSum (z : ℝ) : HasDerivAt bumpSum
    (deriv expNegInvGlue (edge + z) - deriv expNegInvGlue (edge - z)) z := by
  refine (((hasDerivAt_bump (edge + z)).comp z ((hasDerivAt_id z).const_add edge)).add
    ((hasDerivAt_bump (edge - z)).comp z ((hasDerivAt_id z).const_sub edge))).congr_deriv ?_
  simp
  ring

theorem bumpDiff_zero : bumpDiff 0 = 0 := by simp [bumpDiff]

theorem bumpDiff_pos {z : ℝ} (hz : 0 < z) : 0 < bumpDiff z := sub_pos.2 (Shell.bump_lt hz)

theorem bumpDiff_neg (z : ℝ) : bumpDiff (-z) = -bumpDiff z := by
  simp [bumpDiff, ← sub_eq_add_neg]

theorem bumpSum_neg (z : ℝ) : bumpSum (-z) = bumpSum z := by
  simp [bumpSum, ← sub_eq_add_neg, add_comm]

theorem mul_bumpDiff_pos {z : ℝ} (hz : z ≠ 0) : 0 < z * bumpDiff z := by
  rcases lt_or_gt_of_ne hz with h | h
  · have h1 := bumpDiff_pos (neg_pos.2 h)
    rw [bumpDiff_neg] at h1
    nlinarith
  · exact mul_pos h (bumpDiff_pos h)

theorem mul_bumpDiff_nonneg (z : ℝ) : 0 ≤ z * bumpDiff z := by
  rcases eq_or_ne z 0 with rfl | h
  · simp
  · exact (mul_bumpDiff_pos h).le

theorem deriv_bump_le_two (x : ℝ) : deriv expNegInvGlue x ≤ 2 := by
  rcases le_or_gt x 0 with hx | hx
  · obtain ⟨d, hd, -, -, h0⟩ := Sutured.Test.exists_deriv_expNegInvGlue x
    rw [hd.deriv, h0 hx]
    norm_num
  · rw [(hasDerivAt_expNegInvGlue hx).deriv, Real.exp_neg, div_le_iff₀ (by positivity),
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h := Real.quadratic_le_exp_of_nonneg (x := x⁻¹) (by positivity)
    have h2 : x⁻¹ ^ 2 * x ^ 2 = 1 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x), inv_pos.2 hx]

theorem ninth_le_deriv_bump {x : ℝ} (hx : 1 / 2 ≤ x) (hx' : x ≤ 1) :
    1 / 9 ≤ deriv expNegInvGlue x := by
  rw [(hasDerivAt_expNegInvGlue (by linarith)).deriv, le_div_iff₀ (by positivity)]
  have h1 : x⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
  have h2 : Real.exp 2 < 9 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos (1 : ℝ)]
  have h3 : (1 : ℝ) / 9 ≤ Real.exp (-x⁻¹) := by
    refine le_trans ?_ (Real.exp_le_exp.2 (neg_le_neg h1))
    rw [Real.exp_neg, one_div, inv_le_inv₀ (by norm_num) (Real.exp_pos _)]
    exact h2.le
  nlinarith

theorem bumpDiff_le {z : ℝ} (hz : 0 ≤ z) : bumpDiff z ≤ 4 * z := by
  have h : MonotoneOn (fun w => 4 * w - bumpDiff w) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun w => 4 - bumpSlope w)
      (fun w _ => (((hasDerivAt_id w).const_mul 4).sub
        (hasDerivAt_bumpDiff w)).continuousAt.continuousWithinAt)
      (fun w _ => ((((hasDerivAt_id w).const_mul 4).sub (hasDerivAt_bumpDiff w)).congr_deriv
        (by simp)).hasDerivWithinAt) fun w _ => ?_
    have h1 := deriv_bump_le_two (edge + w)
    have h2 := deriv_bump_le_two (edge - w)
    show 0 ≤ 4 - bumpSlope w
    unfold bumpSlope
    linarith
  have := h self_mem_Ici (mem_Ici.2 hz) hz
  simp only [bumpDiff_zero, mul_zero, sub_zero] at this
  linarith

theorem le_bumpDiff {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1 / 5) : 2 / 9 * z ≤ bumpDiff z := by
  have h : MonotoneOn (fun w => bumpDiff w - 2 / 9 * w) (Icc 0 (1 / 5)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun w => bumpSlope w - 2 / 9)
      (fun w _ => ((hasDerivAt_bumpDiff w).sub
        ((hasDerivAt_id w).const_mul (2 / 9))).continuousAt.continuousWithinAt)
      (fun w _ => (((hasDerivAt_bumpDiff w).sub ((hasDerivAt_id w).const_mul (2 / 9))).congr_deriv
        (by simp)).hasDerivWithinAt) fun w hw => ?_
    obtain ⟨hw0, hw1⟩ : w ∈ Icc (0 : ℝ) (1 / 5) := interior_subset hw
    have he : edge ≤ 3 / 4 := by nlinarith [Shell.edge_sq, Shell.edge_pos]
    have he' : 7 / 10 ≤ edge := by nlinarith [Shell.edge_sq, Shell.edge_pos]
    have h1 := ninth_le_deriv_bump (x := edge + w) (by linarith) (by linarith)
    have h2 := ninth_le_deriv_bump (x := edge - w) (by linarith) (by linarith)
    show 0 ≤ bumpSlope w - 2 / 9
    unfold bumpSlope
    linarith
  have := h (left_mem_Icc.2 (by norm_num)) ⟨hz, hz'⟩ hz
  simp only [bumpDiff_zero, mul_zero, sub_zero] at this
  linarith

/-! ### The height near the hole -/

/-- How near the distance from the centre is to that of the small sphere, at most one outside. -/
def nearness (s : ℝ) : ℝ := ((s - 1) / s) ^ 2

/-- The summand of the denominator near the hole. -/
def defect (y : Space) : ℝ := 1000 * (1 - capWeight (polar y) * nearness ‖y‖)

/-- The height near the hole. -/
def centralHeight (y : Space) : ℝ := bumpDiff (polar y) / (bumpSum (polar y) + 2 * defect y)

/-- The height of the shell near the equator, as a function of the axial coordinate. -/
def flatHeight (z : ℝ) : ℝ := bumpDiff z / (bumpSum z + 2)

/-- What is added to the height of the shell, in the chart. -/
def heightChange (y : Space) : ℝ :=
  (1 - blend ‖y‖) * (centralHeight y - flatHeight (y 2 / 10))

theorem heightChange_of_far {y : Space} (hy : 2 ≤ ‖y‖) : heightChange y = 0 := by
  rw [heightChange, blend_of_ge (by linarith), sub_self, zero_mul]

theorem abs_polar_le_one (y : Space) : |polar y| ≤ 1 := by
  rw [polar, abs_div, abs_norm]
  exact div_le_one_of_le₀ (PiLp.norm_apply_le y 2) (norm_nonneg y)

theorem nearness_le_one {s : ℝ} (hs : 1 / 2 ≤ s) : nearness s ≤ 1 := by
  rw [nearness, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos (show (0 : ℝ) < s by linarith),
    div_le_one (by linarith), abs_le]
  constructor <;> linarith

theorem eq_half_of_nearness_eq_one {s : ℝ} (hs : 1 / 2 ≤ s) (h : nearness s = 1) : s = 1 / 2 := by
  rw [nearness, div_pow, div_eq_one_iff_eq (pow_ne_zero 2 (by linarith))] at h
  nlinarith

theorem defect_nonneg {y : Space} (hy : 1 / 2 ≤ ‖y‖) : 0 ≤ defect y := by
  have h1 := nearness_le_one hy
  have h2 := Shell.capWeight_le_one (polar y)
  have h3 := Shell.capWeight_nonneg (polar y)
  have h4 : 0 ≤ nearness ‖y‖ := sq_nonneg _
  unfold defect
  nlinarith

theorem centralDenom_pos {y : Space} (hy : 1 / 2 ≤ ‖y‖) :
    0 < bumpSum (polar y) + 2 * defect y := by
  linarith [bumpSum_pos (polar y), defect_nonneg hy]

theorem contDiffAt_centralHeight {y : Space} (hy : 1 / 2 ≤ ‖y‖) :
    ContDiffAt ℝ ∞ centralHeight y := by
  have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hn : ContDiffAt ℝ ∞ (fun z : Space => ‖z‖) y := contDiffAt_norm ℝ hy0
  have hp : ContDiffAt ℝ ∞ polar y :=
    (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt.div hn
      (norm_ne_zero_iff.2 hy0)
  have hb : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hP := hb.contDiffAt.comp y ((contDiffAt_const (c := edge)).add hp)
  have hM := hb.contDiffAt.comp y ((contDiffAt_const (c := edge)).sub hp)
  exact (hP.sub hM).div ((hP.add hM).add (contDiffAt_const.mul (contDiffAt_const.mul
    (contDiffAt_const.sub ((Shell.contDiff_capWeight.contDiffAt.comp y hp).mul
      (((hn.sub contDiffAt_const).div hn (norm_ne_zero_iff.2 hy0)).pow 2))))))
    (centralDenom_pos hy).ne'

theorem contDiff_flatHeight : ContDiff ℝ ∞ flatHeight := by
  have hb : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hP := hb.comp ((contDiff_const (c := edge)).add contDiff_id)
  have hM := hb.comp ((contDiff_const (c := edge)).sub contDiff_id)
  exact (hP.sub hM).div ((hP.add hM).add contDiff_const) fun z =>
    (show 0 < bumpSum z + 2 by linarith [bumpSum_pos z]).ne'

theorem contDiffAt_heightChange {y : Space} (hy : 1 / 2 ≤ ‖y‖) :
    ContDiffAt ℝ ∞ heightChange y := by
  have hy0 : y ≠ 0 := norm_pos_iff.1 (by linarith)
  refine (contDiffAt_const.sub (Real.smoothTransition.contDiff.contDiffAt.comp y
    (((contDiffAt_norm ℝ hy0).sub contDiffAt_const).mul contDiffAt_const))).mul
      ((contDiffAt_centralHeight hy).sub ?_)
  exact contDiff_flatHeight.contDiffAt.comp y
    ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).contDiff.contDiffAt.div_const _)

theorem abs_centralHeight_le_one {y : Space} (hy : 1 / 2 ≤ ‖y‖) : |centralHeight y| ≤ 1 := by
  rw [centralHeight, abs_div, abs_of_pos (centralDenom_pos hy),
    div_le_one (centralDenom_pos hy)]
  linarith [abs_bumpDiff_le_bumpSum (polar y), defect_nonneg hy]

theorem abs_flatHeight_le_one (z : ℝ) : |flatHeight z| ≤ 1 := by
  have h : 0 < bumpSum z + 2 := by linarith [bumpSum_pos z]
  rw [flatHeight, abs_div, abs_of_pos h, div_le_one h]
  linarith [abs_bumpDiff_le_bumpSum z]

/-- In the ring where the two heights are mixed that of the shell is the further from zero. -/
theorem centralHeight_le_flatHeight {y : Space} (h1 : 8 / 5 ≤ ‖y‖) (h2 : ‖y‖ ≤ 2)
    (hp : 0 ≤ polar y) : centralHeight y ≤ flatHeight (y 2 / 10) := by
  set ζ := polar y with hζ
  have hz : y 2 / 10 = ‖y‖ * ζ / 10 := by
    rw [hζ, polar, mul_div_cancel₀ _ (show ‖y‖ ≠ 0 by linarith)]
  have hζ1 := (abs_le.1 (abs_polar_le_one y)).2
  rw [hz]
  set z := ‖y‖ * ζ / 10 with hzd
  have hz0 : 0 ≤ z := by rw [hzd]; exact div_nonneg (mul_nonneg (by linarith) hp) (by norm_num)
  have hz5 : z ≤ 1 / 5 := by rw [hzd]; nlinarith
  have hD : bumpDiff ζ ≤ 4 * ζ := bumpDiff_le hp
  have hk : 2 / 9 * z ≤ bumpDiff z := le_bumpDiff hz0 hz5
  have hV : 750 ≤ defect y := by
    have hn : nearness ‖y‖ ≤ 1 / 4 := by
      rw [nearness, div_pow, div_le_iff₀ (pow_pos (by linarith) 2)]
      nlinarith
    have h3 := Shell.capWeight_le_one (polar y)
    have h4 := Shell.capWeight_nonneg (polar y)
    have h5 : 0 ≤ nearness ‖y‖ := sq_nonneg _
    unfold defect
    nlinarith
  have hS := bumpSum_pos ζ
  have hSz : bumpSum z + 2 ≤ 4 := by
    have e : ∀ x, expNegInvGlue x ≤ 1 := fun x => by
      rcases le_or_gt x 0 with h | h
      · rw [expNegInvGlue.zero_of_nonpos h]; norm_num
      · simp only [expNegInvGlue, not_le.2 h, if_false]
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 h.le))
    unfold bumpSum
    linarith [e (edge + z), e (edge - z)]
  have hzζ : 4 / 25 * ζ ≤ z := by rw [hzd]; nlinarith
  have hSz0 : 0 < bumpSum z + 2 := by linarith [bumpSum_pos z]
  have hden : 0 < bumpSum ζ + 2 * defect y := by linarith
  rw [centralHeight, flatHeight, ← hζ, div_le_div_iff₀ hden hSz0]
  calc bumpDiff ζ * (bumpSum z + 2) ≤ 4 * ζ * 4 :=
        mul_le_mul hD hSz hSz0.le (by linarith)
    _ ≤ 2 / 9 * z * 1500 := by nlinarith
    _ ≤ bumpDiff z * (bumpSum ζ + 2 * defect y) :=
        mul_le_mul hk (by linarith) (by norm_num) ((by linarith : (0 : ℝ) ≤ 2 / 9 * z).trans hk)

/-- In that ring the difference of the two heights has the sign of the colatitude. -/
theorem polar_mul_diff_nonneg {y : Space} (h1 : 8 / 5 ≤ ‖y‖) (h2 : ‖y‖ ≤ 2) :
    0 ≤ polar y * (flatHeight (y 2 / 10) - centralHeight y) := by
  rcases le_total 0 (polar y) with hp | hp
  · exact mul_nonneg hp (sub_nonneg.2 (centralHeight_le_flatHeight h1 h2 hp))
  · have hr : ∀ z : Space, polar (-z) = -polar z := fun z => by simp [polar, neg_div]
    have h := centralHeight_le_flatHeight (y := -y) (by rwa [norm_neg]) (by rwa [norm_neg])
      (by rw [hr]; linarith)
    have hcap : capWeight (-polar y) = capWeight (polar y) := by simp [capWeight]
    simp only [centralHeight, flatHeight, defect, hr, hcap, norm_neg, PiLp.neg_apply, neg_div,
      bumpDiff_neg, bumpSum_neg, neg_le_neg_iff] at h
    exact mul_nonneg_of_nonpos_of_nonpos hp (sub_nonpos.2 h)

/-! ### The height -/

/-- The height, in space. -/
def spaceHeight (x : Space) : ℝ := Shell.ambientHeight x + extend heightChange 0 x

/-- The height on the holed shell. -/
def height (p : HoledShell) : ℝ := spaceHeight p.val

theorem shellHeight_point {y : Space} (hy : y ∈ box) (h : |y 2| ≤ 5) :
    Shell.ambientHeight (point y) = flatHeight (y 2 / 10) := by
  have hz : |axial (point y)| ≤ 1 / 2 := by
    rw [axial_point hy, abs_div, abs_of_pos (show (0 : ℝ) < 10 by norm_num)]
    linarith
  rw [Shell.ambientHeight, Shell.heightDenom, Shell.capWeight_of_abs_le_half hz, axial_point hy,
    mul_zero, sub_zero, mul_one, flatHeight, bumpSum]

theorem spaceHeight_point {y : Space} (hy : y ∈ box) (h : |y 2| ≤ 5) :
    spaceHeight (point y) =
      blend ‖y‖ * flatHeight (y 2 / 10) + (1 - blend ‖y‖) * centralHeight y := by
  rw [spaceHeight, extend_point (fun _ h => heightChange_of_far h) hy, shellHeight_point hy h,
    heightChange]
  ring

theorem spaceHeight_of_far {x : Space} (h : x ∈ domain → 19 / 10 ≤ ‖coord x‖) :
    spaceHeight x = Shell.ambientHeight x := by
  rw [spaceHeight, add_eq_left]
  by_cases hx : x ∈ domain
  · rw [extend_of_mem (fun _ h => heightChange_of_far h) hx, heightChange, blend_of_ge (h hx),
      sub_self, zero_mul]
  · exact extend_eq_of_far (fun _ h => heightChange_of_far h) fun h => absurd h hx

theorem contDiffAt_spaceHeight (p : HoledShell) : ContDiffAt ℝ ∞ spaceHeight p.val :=
  (Shell.contDiffAt_ambientHeight (Shell.mk _ (val_mem_shell p))).add
    (contDiffAt_extend (fun _ h => heightChange_of_far h) p.val fun hx =>
      contDiffAt_heightChange (half_le_norm_coord p hx))

theorem contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height := fun p =>
  (contDiffAt_spaceHeight p).contMDiffAt.comp p (contMDiff_val p)

/-- Every point is either outside the chart ball or has coordinates in it. -/
theorem far_or_exists (p : HoledShell) :
    (p.val ∈ domain → 19 / 10 ≤ ‖coord p.val‖) ∨
      ∃ y ∈ box, point y = p.val ∧ 1 / 2 ≤ ‖y‖ ∧ ‖y‖ < 2 ∧ |y 2| < 5 / 2 := by
  refine or_iff_not_imp_left.2 fun h => ?_
  push Not at h
  obtain ⟨hd, hn⟩ := h
  refine ⟨coord p.val, coord_mem hd, point_coord hd, half_le_norm_coord p hd, by linarith, ?_⟩
  have := PiLp.norm_apply_le (coord p.val) 2
  rw [Real.norm_eq_abs] at this
  linarith

theorem height_mem_Icc (p : HoledShell) : height p ∈ Icc (-1 : ℝ) 1 := by
  rcases far_or_exists p with h | ⟨y, hy, hp, h1, -, h3⟩
  · rw [height, spaceHeight_of_far h]
    exact Shell.height_mem_Icc (Shell.mk _ (val_mem_shell p))
  · rw [height, ← hp, spaceHeight_point hy (by linarith)]
    have a := abs_le.1 (abs_flatHeight_le_one (y 2 / 10))
    have b := abs_le.1 (abs_centralHeight_le_one h1)
    have := blend_nonneg ‖y‖
    have := blend_le_one ‖y‖
    constructor <;> nlinarith

/-- The height has the sign of the axial coordinate. -/
theorem axial_mul_height_pos {p : HoledShell} (h : axial p.val ≠ 0) :
    0 < axial p.val * height p := by
  rcases far_or_exists p with hf | ⟨y, hy, hp, h1, -, h3⟩
  · rw [height, spaceHeight_of_far hf]
    rcases lt_or_gt_of_ne h with h' | h'
    · exact mul_pos_of_neg_of_neg h' (Shell.height_neg (p := Shell.mk _ (val_mem_shell p)) h')
    · exact mul_pos h' (Shell.height_pos (p := Shell.mk _ (val_mem_shell p)) h')
  · rw [← hp, axial_point hy] at h ⊢
    rw [height, ← hp, spaceHeight_point hy (by linarith)]
    have hn : 0 < ‖y‖ := by linarith
    have hp0 : polar y ≠ 0 := by
      intro h0
      rw [polar, div_eq_zero_iff, or_iff_left hn.ne'] at h0
      exact h (by rw [h0, zero_div])
    have a : 0 < y 2 / 10 * flatHeight (y 2 / 10) := by
      rw [flatHeight, ← mul_div_assoc]
      exact div_pos (mul_bumpDiff_pos h) (by linarith [bumpSum_pos (y 2 / 10)])
    have b : 0 < y 2 / 10 * centralHeight y := by
      rw [centralHeight, ← mul_div_assoc]
      refine div_pos ?_ (centralDenom_pos h1)
      rw [show y 2 / 10 = ‖y‖ / 10 * polar y by rw [polar]; field_simp, mul_assoc]
      exact mul_pos (by positivity) (mul_bumpDiff_pos hp0)
    rw [mul_add, mul_left_comm, mul_left_comm (y 2 / 10)]
    rcases (blend_nonneg ‖y‖).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul, zero_add, sub_zero, one_mul]
      exact b
    · exact add_pos_of_pos_of_nonneg (mul_pos h0 a)
        (mul_nonneg (sub_nonneg.2 (blend_le_one _)) b.le)

theorem height_eq_zero_iff (p : HoledShell) : height p = 0 ↔ axial p.val = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    have := axial_mul_height_pos hn
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  · rcases far_or_exists p with hf | ⟨y, hy, hp, h1, -, h3⟩
    · rw [height, spaceHeight_of_far hf]
      exact (Shell.height_eq_zero_iff (Shell.mk _ (val_mem_shell p))).2 h
    · rw [← hp, axial_point hy, div_eq_zero_iff, or_iff_left (by norm_num : (10 : ℝ) ≠ 0)] at h
      rw [height, ← hp, spaceHeight_point hy (by linarith), flatHeight, centralHeight, polar, h]
      simp [bumpDiff_zero]

theorem height_neg {p : HoledShell} (h : axial p.val < 0) : height p < 0 := by
  have := axial_mul_height_pos h.ne
  nlinarith

theorem height_pos {p : HoledShell} (h : 0 < axial p.val) : 0 < height p := by
  have := axial_mul_height_pos h.ne'
  nlinarith

end Sutured.HoledShell
