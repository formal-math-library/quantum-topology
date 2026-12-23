/-
The height increases along the fields of the holed shell, whose zeros are four.
-/
import Canon.Sutured.Models.HoledShell.Height
import Canon.Sutured.Models.ShellGenerators

/-!
# The height increases along the fields

The fields of the holed shell vanish at the poles of the middle sphere and at the two poles of
the sphere of radius one about the centre of the chart.  Everywhere else, but on the edges of the
three bands, the height increases along them.

## Main definitions

* `Sutured.HoledShell.field`: the field on the holed shell.

## Main results

* `Sutured.HoledShell.field_eq_zero_iff`, `Sutured.HoledShell.mfderiv_height_pos`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold

noncomputable section

namespace Sutured.HoledShell

open Shell (Space level axial push bumpDiff capWeight edge)

/-- The field on the holed shell. -/
def field (P : Twists) (p : HoledShell) : TangentSpace (𝓡∂ 3) p := vector (spaceField P) p

theorem contMDiff_field (P : Twists) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun p => (⟨p, field P p⟩ : TangentBundle (𝓡∂ 3) HoledShell)) :=
  contMDiff_vector fun _ hx => contDiffAt_spaceField P hx

theorem mvfderiv_field (P : Twists) (p : HoledShell) :
    mvfderiv (𝓡∂ 3) val p (field P p) = spaceField P p.val :=
  mvfderiv_vector _ p

theorem field_eq_zero_iff_space (P : Twists) (p : HoledShell) :
    field P p = 0 ↔ spaceField P p.val = 0 := by
  rw [← mvfderiv_field]
  exact ((bijective_mvfderiv_val p).1.eq_iff' (map_zero _)).symm

/-! ### Outside the chart ball -/

theorem capWeight_mul_levelSpeed (P : Twists) (x : Space) :
    capWeight (axial x) * levelSpeed P x = capWeight (axial x) * (level x * push (axial x)) := by
  rcases le_total (1 / 2) |axial x| with h | h
  · rw [levelSpeed, twistTerm_eq_zero (Or.inr h), mul_zero, add_zero]
  · simp [Shell.capWeight_of_abs_le_half h]

theorem meridian_eq_zero_iff (P : Twists) {x : Space} (hx : x ≠ 0) :
    meridian (levelSpeed P x) x = 0 ↔ level x = 0 ∧ axial x ^ 2 = 1 := by
  have hn := norm_ne_zero_iff.2 hx
  have h2 : x 2 = axial x * ‖x‖ := by rw [axial, Shell.dirCoord, div_mul_cancel₀ _ hn]
  have hsp : ∀ {z : ℝ}, z ^ 2 = 1 → push z ≠ 0 ∧ twistTerm (P.at (axial x)) x * (1 - z ^ 2) = 0 :=
    fun {z} hz => ⟨by
      rcases sq_eq_one_iff.1 hz with rfl | rfl
      · rw [Shell.push_of_le (by norm_num)]; norm_num
      · rw [Shell.push_of_le_neg (by norm_num)]; norm_num, by rw [hz, sub_self, mul_zero]⟩
  constructor
  · intro h
    have hS : levelSpeed P x = 0 := by
      have := inner_meridian (levelSpeed P x) hx
      rw [h, inner_zero_right] at this
      linarith
    have e := congrArg (fun v : Space => v 2) h
    simp only [meridian_apply, hS, zero_div, zero_sub, PiLp.zero_apply, if_true, mul_one, h2] at e
    have hz : axial x ^ 2 = 1 := mul_right_cancel₀ hn (by linarith : axial x ^ 2 * ‖x‖ = 1 * ‖x‖)
    refine ⟨?_, hz⟩
    have hhalf : 1 / 2 ≤ |axial x| := by
      rw [show |axial x| = 1 by rw [← Real.sqrt_sq_eq_abs, hz, Real.sqrt_one]]
      norm_num
    rw [levelSpeed, twistTerm_eq_zero (Or.inr hhalf), mul_zero, add_zero] at hS
    exact (mul_eq_zero.1 hS).resolve_right (hsp hz).1
  · rintro ⟨hl, hz⟩
    have hhalf : 1 / 2 ≤ |axial x| := by
      rw [show |axial x| = 1 by rw [← Real.sqrt_sq_eq_abs, hz, Real.sqrt_one]]
      norm_num
    have hS : levelSpeed P x = 0 := by
      rw [levelSpeed, twistTerm_eq_zero (Or.inr hhalf), hl]
      ring
    have hd := Shell.sum_dirCoord_sq hx
    have h0 : Shell.dirCoord 0 x = 0 := by nlinarith [sq_nonneg (Shell.dirCoord 1 x)]
    have h1 : Shell.dirCoord 1 x = 0 := by nlinarith [sq_nonneg (Shell.dirCoord 0 x)]
    ext i
    rw [meridian_apply, hS]
    fin_cases i
    · simp [(div_eq_zero_iff.1 h0).resolve_right hn]
    · simp [(div_eq_zero_iff.1 h1).resolve_right hn]
    · simp [h2]
      linear_combination (-‖x‖) * hz

theorem hasDerivAt_shellHeight {S : ℝ} {c : ℝ → Space} {t : ℝ}
    (hc : HasDerivAt c (meridian S (c t)) t) (hmem : c t ∈ Shell.carrier) (h0 : c t ≠ 0) :
    HasDerivAt (fun r => Shell.ambientHeight (c r))
      (Shell.heightRate (level (c t)) (axial (c t)) S /
        Shell.heightDenom (level (c t)) (axial (c t)) ^ 2) t := by
  have hdl := hasDerivWithinAt_univ.1 (hasDerivWithinAt_level hc.hasDerivWithinAt h0)
  have hdz : HasDerivAt (fun r => axial (c r)) (1 - axial (c t) ^ 2) t :=
    (hasDerivWithinAt_univ.1 (hasDerivWithinAt_dirCoord hc.hasDerivWithinAt h0 2)).congr_deriv
      (by simp [axial, sq])
  have hp := (hasDerivAt_bump (edge + axial (c t))).comp t (hdz.const_add edge)
  have hm := (hasDerivAt_bump (edge - axial (c t))).comp t (hdz.const_sub edge)
  have hw := (Shell.contDiff_capWeight.differentiable (by simp) (axial (c t))).hasDerivAt.comp t hdz
  have hq := (hp.sub hm).div ((hp.add hm).add (((hdl.pow 2).mul hw).const_sub 1 |>.const_mul 2))
    (Shell.heightDenom_pos hmem).ne'
  refine hq.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, Shell.heightRate, Shell.heightDenom, bumpDiff]
  ring

/-! ### In the chart ball -/

theorem norm_inv_smul {y : Space} (hy : y ≠ 0) : ‖(‖y‖⁻¹ • y)‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]

theorem verticalSpeed_pos {y : Space} (hy : |y 2| < 10) : 0 < verticalSpeed y := by
  have h := abs_lt.1 hy
  have : (y 2 / 10) ^ 2 < 1 := by nlinarith
  unfold verticalSpeed
  linarith

theorem turnSpeed_pos {y : Space} (hy : y ≠ 0) (h2 : |y 2| < 10) : 0 < turnSpeed y := by
  have hs := norm_pos_iff.2 hy
  have hv := verticalSpeed_pos h2
  rcases (blend_nonneg ‖y‖).eq_or_lt with h | h
  · simpa [turnSpeed, ← h] using hs
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 (blend_le_one _)) hs.le)
      (mul_pos h hv)

theorem log_mul_sub_one_nonneg {s : ℝ} (hs : 0 < s) : 0 ≤ Real.log s * (s - 1) := by
  rcases le_total 1 s with h | h
  · exact mul_nonneg (Real.log_nonneg h) (sub_nonneg.2 h)
  · exact mul_nonneg_of_nonpos_of_nonpos (Real.log_nonpos hs.le h) (sub_nonpos.2 h)

/-- From the radius `8/5` on there is no twist. -/
theorem radialSpeed_of_large (P : Twists) {y : Space} (hy : 8 / 5 ≤ ‖y‖) :
    radialSpeed P y = (1 - blend ‖y‖) * (‖y‖ * (Real.log ‖y‖ * push (polar y))) +
      blend ‖y‖ * (verticalSpeed y * polar y) := by
  have h : twistBump (Real.log ‖y‖) = 0 := by
    refine twistBump_of_le_abs ?_
    have hl : 9 / 20 ≤ Real.log (8 / 5) := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      nlinarith [Real.exp_bound' (x := (9 / 20 : ℝ)) (by norm_num) (by norm_num) (n := 4)
        (by norm_num), Real.exp_pos (9 / 20 : ℝ)]
    exact (hl.trans (Real.log_le_log (by norm_num) hy)).trans (le_abs_self _)
  rw [radialSpeed, logSpeed, h, zero_mul, add_zero]

/-- Away from the colatitudes of the twist the radial speed has no twist. -/
theorem radialSpeed_of_half_le (P : Twists) {y : Space} (hy : 1 / 2 ≤ |polar y|) :
    radialSpeed P y = (1 - blend ‖y‖) * (‖y‖ * (Real.log ‖y‖ * push (polar y))) +
      blend ‖y‖ * (verticalSpeed y * polar y) := by
  rw [radialSpeed, logSpeed, smallTwist, flatSideTwist_of_half_le hy, mul_zero, mul_zero, add_zero]

/-- Outside radius `8/5` the distance from the centre moves away above and towards it below. -/
theorem polar_mul_radialSpeed_nonneg (P : Twists) {y : Space} (hy : 8 / 5 ≤ ‖y‖)
    (h2 : |y 2| < 10) : 0 ≤ polar y * radialSpeed P y := by
  rw [radialSpeed_of_large P hy, mul_add]
  refine add_nonneg ?_ ?_
  · have hrw : polar y * ((1 - blend ‖y‖) * (‖y‖ * (Real.log ‖y‖ * push (polar y)))) =
        (1 - blend ‖y‖) * (‖y‖ * Real.log ‖y‖) * (polar y * push (polar y)) := by ring
    rw [hrw]
    refine mul_nonneg (mul_nonneg (sub_nonneg.2 (blend_le_one _))
      (mul_nonneg (norm_nonneg y) (Real.log_nonneg (by linarith)))) (Shell.mul_push_nonneg _)
  · have hrw : polar y * (blend ‖y‖ * (verticalSpeed y * polar y)) =
        blend ‖y‖ * verticalSpeed y * polar y ^ 2 := by ring
    rw [hrw]
    exact mul_nonneg (mul_nonneg (blend_nonneg _) (verticalSpeed_pos h2).le) (sq_nonneg _)

theorem mul_push_pos_of_edge_lt {z : ℝ} (h : edge < |z|) : 0 < z * push z := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz] at h
    exact mul_pos (lt_of_le_of_lt Shell.edge_pos.le h) (Shell.push_pos h)
  · rw [abs_of_nonpos hz] at h
    exact mul_pos_of_neg_of_neg (by linarith [Shell.edge_pos]) (Shell.push_neg_of_lt (by linarith))

/-- Beyond the edge the nearness to the unit sphere shrinks below and grows above. -/
theorem sub_one_mul_polar_radialSpeed (P : Twists) {y : Space} (h1 : 1 / 2 ≤ ‖y‖)
    (h2 : |y 2| < 10) (hz : 1 / 2 ≤ |polar y|) :
    0 ≤ (‖y‖ - 1) * (polar y * radialSpeed P y) ∧
      (edge < |polar y| → ‖y‖ ≠ 1 → 0 < (‖y‖ - 1) * (polar y * radialSpeed P y)) := by
  have hs : 0 < ‖y‖ := by linarith
  have hb0 := blend_nonneg ‖y‖
  have hb1 : 0 ≤ 1 - blend ‖y‖ := sub_nonneg.2 (blend_le_one _)
  have hsecond : 0 ≤ blend ‖y‖ * (‖y‖ - 1) * (verticalSpeed y * polar y ^ 2) := by
    rcases le_total ‖y‖ (8 / 5) with h | h
    · simp [blend_of_le h]
    · exact mul_nonneg (mul_nonneg hb0 (by linarith))
        (mul_nonneg (verticalSpeed_pos h2).le (sq_nonneg _))
  have hfirst : 0 ≤ (1 - blend ‖y‖) * ‖y‖ * (Real.log ‖y‖ * (‖y‖ - 1)) *
      (polar y * push (polar y)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hb1 hs.le) (log_mul_sub_one_nonneg hs))
      (Shell.mul_push_nonneg _)
  have e : (‖y‖ - 1) * (polar y * radialSpeed P y) =
      (1 - blend ‖y‖) * ‖y‖ * (Real.log ‖y‖ * (‖y‖ - 1)) * (polar y * push (polar y)) +
        blend ‖y‖ * (‖y‖ - 1) * (verticalSpeed y * polar y ^ 2) := by
    rw [radialSpeed_of_half_le P hz]
    ring
  refine ⟨e ▸ add_nonneg hfirst hsecond, fun he hne => e ▸ ?_⟩
  rcases (blend_nonneg ‖y‖).eq_or_lt with hb | hb
  · refine add_pos_of_pos_of_nonneg (mul_pos (mul_pos (mul_pos (by rw [← hb]; norm_num) hs) ?_)
      (mul_push_pos_of_edge_lt he)) hsecond
    rcases lt_or_gt_of_ne hne with h | h
    · exact mul_pos_of_neg_of_neg (Real.log_neg hs h) (sub_neg.2 h)
    · exact mul_pos (Real.log_pos h) (sub_pos.2 h)
  · refine add_pos_of_nonneg_of_pos hfirst (mul_pos (mul_pos hb ?_) (mul_pos (verticalSpeed_pos h2)
      (sq_pos_of_ne_zero (abs_pos.1 (by linarith)))))
    by_contra h
    rw [blend_of_le (by linarith [not_lt.1 h])] at hb
    exact lt_irrefl _ hb

/-- The vertical speed in the chart is positive outside radius `8/5`. -/
theorem centralField_two_pos (P : Twists) {y : Space} (hy : 8 / 5 ≤ ‖y‖) (h2 : |y 2| < 10) :
    0 < turnSpeed y * (1 - polar y ^ 2) + radialSpeed P y * polar y := by
  have hA := turnSpeed_pos (norm_pos_iff.1 (by linarith)) h2
  have hB := polar_mul_radialSpeed_nonneg P hy h2
  have hp : polar y ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_polar_le_one y)
  rcases hp.lt_or_eq with h | h
  · nlinarith [mul_pos hA (sub_pos.2 h)]
  · have habs : |polar y| = 1 := by rw [← Real.sqrt_sq_eq_abs, h, Real.sqrt_one]
    have := (sub_one_mul_polar_radialSpeed P (y := y) (by linarith) h2
      (by rw [habs]; norm_num)).2 (by rw [habs]; linarith [Shell.edge_lt]) (by linarith)
    rw [h, sub_self, mul_zero, zero_add]
    nlinarith

theorem centralField_eq_zero_iff (P : Twists) {y : Space} (h1 : 1 / 2 ≤ ‖y‖) (h2 : |y 2| < 10) :
    centralField P y = 0 ↔ ‖y‖ = 1 ∧ polar y ^ 2 = 1 := by
  have hy : y ≠ 0 := norm_pos_iff.1 (by linarith)
  have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  constructor
  · intro h
    have hR : radialSpeed P y = 0 := by
      have e : ⟪‖y‖⁻¹ • y, centralField P y⟫ = radialSpeed P y := by
        simp only [centralField, inner_add_right, real_inner_smul_right, inner_sub_right,
          real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right, conj_trivial, one_mul,
          norm_inv_smul hy, PiLp.smul_apply, smul_eq_mul, polar]
        field_simp
        ring
      rw [h, inner_zero_right] at e
      exact e.symm
    have e := congrArg (fun v : Space => v 2) h
    simp [centralField, hR, (turnSpeed_pos hy h2).ne', sub_eq_zero] at e
    have hp : polar y ^ 2 = 1 := by
      rw [sq]
      refine Eq.trans ?_ e.symm
      rw [polar]
      ring
    have habs : |polar y| = 1 := by rw [← Real.sqrt_sq_eq_abs, hp, Real.sqrt_one]
    refine ⟨?_, hp⟩
    by_contra hne
    have := (sub_one_mul_polar_radialSpeed P h1 h2 (by rw [habs]; norm_num)).2
      (by rw [habs]; linarith [Shell.edge_lt]) hne
    rw [hR, mul_zero, mul_zero] at this
    exact lt_irrefl _ this
  · rintro ⟨hs, hp⟩
    have habs : |polar y| = 1 := by rw [← Real.sqrt_sq_eq_abs, hp, Real.sqrt_one]
    have hR : radialSpeed P y = 0 := by
      rw [radialSpeed_of_half_le P (by rw [habs]; norm_num), hs, Real.log_one,
        blend_of_le (by norm_num)]
      ring
    have h2' : y 2 = polar y := by rw [polar, hs, div_one]
    have hsum : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 = 1 := by
      have := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) y
      simp [Fin.sum_univ_three, hs, sq_abs] at this
      linarith
    rw [h2'] at hsum
    have h0 : y 0 = 0 := by nlinarith [sq_nonneg (y 1)]
    have h1' : y 1 = 0 := by nlinarith [sq_nonneg (y 0)]
    rw [centralField, hR, zero_smul, add_zero]
    convert smul_zero (turnSpeed y) using 2
    ext i
    fin_cases i
    · simp [h0]
    · simp [h1']
    · simp [h2', hs, ← sq, hp]

theorem hasDerivAt_nearness {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt nearness (2 * (s - 1) / s ^ 3) s := by
  refine ((((hasDerivAt_id s).sub_const 1).div (hasDerivAt_id s) hs).pow 2).congr_deriv ?_
  simp
  field_simp

/-- The numerator of the rate of change of the height near the hole. -/
def centralRate (P : Twists) (y : Space) : ℝ :=
  turnSpeed y / ‖y‖ * (1 - polar y ^ 2) *
      (2 * (deriv expNegInvGlue (edge + polar y) * expNegInvGlue (edge - polar y) +
          deriv expNegInvGlue (edge - polar y) * expNegInvGlue (edge + polar y)) +
        2 * defect y * bumpSlope (polar y)) +
    2000 * bumpDiff (polar y) *
      (deriv capWeight (polar y) * (turnSpeed y / ‖y‖ * (1 - polar y ^ 2)) * nearness ‖y‖ +
        capWeight (polar y) * (2 * (‖y‖ - 1) / ‖y‖ ^ 3 * radialSpeed P y))

theorem hasDerivAt_centralHeight {P : Twists} {c : ℝ → Space} {t : ℝ}
    (hc : HasDerivAt c (centralField P (c t)) t) (h : 1 / 2 ≤ ‖c t‖) :
    HasDerivAt (fun r => centralHeight (c r))
      (centralRate P (c t) / (bumpSum (polar (c t)) + 2 * defect (c t)) ^ 2) t := by
  have h0 : c t ≠ 0 := norm_pos_iff.1 (by linarith)
  obtain ⟨hs, hd⟩ := hasDerivWithinAt_central hc.hasDerivWithinAt h0
  have hsd := hasDerivWithinAt_univ.1 hs
  have hz : HasDerivAt (fun r => polar (c r))
      (turnSpeed (c t) / ‖c t‖ * (1 - polar (c t) ^ 2)) t :=
    (hasDerivWithinAt_univ.1 (hd 2)).congr_deriv (by simp [polar, sq])
  have hD := (hasDerivAt_bumpDiff (polar (c t))).comp t hz
  have hS := (hasDerivAt_bumpSum (polar (c t))).comp t hz
  have hw := (Shell.contDiff_capWeight.differentiable (by simp) (polar (c t))).hasDerivAt.comp t hz
  have hn := (hasDerivAt_nearness (norm_ne_zero_iff.2 h0)).comp t hsd
  have hV := (((hw.mul hn).const_sub 1).const_mul 1000).const_mul 2
  refine (hD.div (hS.add hV) (centralDenom_pos h).ne').congr_deriv ?_
  simp only [Function.comp_apply, Pi.mul_apply, Pi.add_apply, centralRate, defect, bumpSlope,
    bumpSum, bumpDiff]
  ring

theorem centralRate_nonneg (P : Twists) {y : Space} (h1 : 1 / 2 ≤ ‖y‖) (h2 : |y 2| < 10) :
    0 ≤ centralRate P y ∧ (¬(‖y‖ = 1 ∧ polar y ^ 2 = 1) →
      ¬(‖y‖ = 1 / 2 ∧ |polar y| = edge) → 0 < centralRate P y) := by
  have hy : y ≠ 0 := norm_pos_iff.1 (by linarith)
  set ζ := polar y
  have hrot : 0 < turnSpeed y / ‖y‖ := div_pos (turnSpeed_pos hy h2) (norm_pos_iff.2 hy)
  have hζ : ζ ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_polar_le_one y)
  have hP' := Shell.deriv_bump_nonneg (edge + ζ)
  have hQ' := Shell.deriv_bump_nonneg (edge - ζ)
  have hP := expNegInvGlue.nonneg (edge + ζ)
  have hQ := expNegInvGlue.nonneg (edge - ζ)
  have hV := defect_nonneg h1
  have hsl := bumpSlope_pos ζ
  have hDcap : 0 ≤ bumpDiff ζ * deriv capWeight ζ := by
    rcases eq_or_ne ζ 0 with h0 | h0
    · simp [h0, bumpDiff_zero]
    · refine nonneg_of_mul_nonneg_left (a := bumpDiff ζ * deriv capWeight ζ) ?_
        (sq_pos_of_ne_zero h0)
      have := mul_nonneg (mul_bumpDiff_nonneg ζ) (Shell.mul_deriv_capWeight_nonneg ζ)
      linarith
  have hB : 0 ≤ capWeight ζ * (bumpDiff ζ * ((‖y‖ - 1) * radialSpeed P y)) ∧
      (edge < |ζ| → ‖y‖ ≠ 1 →
        0 < capWeight ζ * (bumpDiff ζ * ((‖y‖ - 1) * radialSpeed P y))) := by
    rcases le_total |ζ| (1 / 2) with hh | hh
    · rw [Shell.capWeight_of_abs_le_half hh, zero_mul]
      exact ⟨le_rfl, fun h => absurd h (by linarith [Shell.half_lt_edge])⟩
    · obtain ⟨ha, hb⟩ := sub_one_mul_polar_radialSpeed P h1 h2 hh
      have h0 : ζ ≠ 0 := abs_pos.1 (by linarith)
      have e : capWeight ζ * (bumpDiff ζ * ((‖y‖ - 1) * radialSpeed P y)) =
          capWeight ζ * (ζ * bumpDiff ζ) * ((‖y‖ - 1) * (ζ * radialSpeed P y)) / ζ ^ 2 := by
        field_simp
      rw [e]
      refine ⟨div_nonneg (mul_nonneg (mul_nonneg (Shell.capWeight_nonneg _)
        (mul_bumpDiff_nonneg _)) ha) (sq_nonneg _), fun he hne => ?_⟩
      rw [Shell.capWeight_of_edge_le he.le, one_mul]
      exact div_pos (mul_pos (mul_bumpDiff_pos h0) (hb he hne)) (sq_pos_of_ne_zero h0)
  have hgoal : centralRate P y =
      turnSpeed y / ‖y‖ * (1 - ζ ^ 2) * (2 * (deriv expNegInvGlue (edge + ζ) *
          expNegInvGlue (edge - ζ) + deriv expNegInvGlue (edge - ζ) *
            expNegInvGlue (edge + ζ)) + 2 * defect y * bumpSlope ζ) +
        2000 * (turnSpeed y / ‖y‖ * (1 - ζ ^ 2)) * nearness ‖y‖ *
          (bumpDiff ζ * deriv capWeight ζ) +
        4000 / ‖y‖ ^ 3 * (capWeight ζ * (bumpDiff ζ * ((‖y‖ - 1) * radialSpeed P y))) := by
    simp only [centralRate, ζ]
    ring
  have h3 : 0 < 4000 / ‖y‖ ^ 3 := div_pos (by norm_num) (pow_pos (norm_pos_iff.2 hy) 3)
  have hn0 : 0 ≤ nearness ‖y‖ := sq_nonneg _
  have hT1 : 0 ≤ turnSpeed y / ‖y‖ * (1 - ζ ^ 2) * (2 * (deriv expNegInvGlue (edge + ζ) *
      expNegInvGlue (edge - ζ) + deriv expNegInvGlue (edge - ζ) * expNegInvGlue (edge + ζ)) +
        2 * defect y * bumpSlope ζ) :=
    mul_nonneg (mul_nonneg hrot.le (by linarith)) (by positivity)
  have hT2 : 0 ≤ 2000 * (turnSpeed y / ‖y‖ * (1 - ζ ^ 2)) * nearness ‖y‖ *
      (bumpDiff ζ * deriv capWeight ζ) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hrot.le (by linarith))) hn0) hDcap
  refine ⟨hgoal ▸ add_nonneg (add_nonneg hT1 hT2) (mul_nonneg h3.le hB.1), fun hz he => ?_⟩
  rw [hgoal]
  by_cases hA : ζ ^ 2 < 1 ∧ 0 < defect y
  · refine add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg ?_ hT2) (mul_nonneg h3.le hB.1)
    exact mul_pos (mul_pos hrot (sub_pos.2 hA.1))
      (add_pos_of_nonneg_of_pos (by positivity) (mul_pos (mul_pos two_pos hA.2) hsl))
  · have hcase : edge < |ζ| ∧ ‖y‖ ≠ 1 := by
      by_cases hzz : ζ ^ 2 < 1
      · have h0 : capWeight ζ * nearness ‖y‖ = 1 := by
          have : ¬0 < defect y := fun h => hA ⟨hzz, h⟩
          have h := le_antisymm (not_lt.1 this) hV
          simp only [defect, ζ] at h ⊢
          linarith
        have hw : capWeight ζ = 1 := by
          nlinarith [Shell.capWeight_le_one ζ, Shell.capWeight_nonneg ζ, nearness_le_one h1]
        rw [hw, one_mul] at h0
        have hh := eq_half_of_nearness_eq_one h1 h0
        exact ⟨lt_of_le_of_ne (Shell.capWeight_eq_one hw) fun h => he ⟨hh, h.symm⟩,
          by rw [hh]; norm_num⟩
      · have h1' : ζ ^ 2 = 1 := le_antisymm hζ (not_lt.1 hzz)
        refine ⟨?_, fun h => hz ⟨h, h1'⟩⟩
        rw [show |ζ| = 1 by rw [← Real.sqrt_sq_eq_abs, h1', Real.sqrt_one]]
        linarith [Shell.edge_lt]
    exact add_pos_of_nonneg_of_pos (add_nonneg hT1 hT2)
      (mul_pos h3 (hB.2 hcase.1 hcase.2))

theorem hasDerivAt_flatHeight (z : ℝ) : HasDerivAt flatHeight
    ((2 * (deriv expNegInvGlue (edge + z) * expNegInvGlue (edge - z) +
      deriv expNegInvGlue (edge - z) * expNegInvGlue (edge + z)) + 2 * bumpSlope z) /
        (bumpSum z + 2) ^ 2) z := by
  refine ((hasDerivAt_bumpDiff z).div ((hasDerivAt_bumpSum z).add_const 2)
    (by linarith [bumpSum_pos z] : bumpSum z + 2 ≠ 0)).congr_deriv ?_
  simp only [bumpSlope, bumpSum, bumpDiff]
  ring

theorem deriv_blend_nonneg (s : ℝ) : 0 ≤ deriv blend s :=
  Monotone.deriv_nonneg fun _ _ h => Real.smoothTransition.monotone (by linarith)

theorem hasDerivAt_blend (s : ℝ) : HasDerivAt blend (deriv blend s) s :=
  (((Real.smoothTransition.contDiff (n := 1)).comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const)).differentiable (by simp) s).hasDerivAt

/-- The height in the chart increases along the central field. -/
theorem exists_hasDerivAt_mixed (P : Twists) {y : Space} (h1 : 1 / 2 ≤ ‖y‖) (hn : ‖y‖ ≤ 2)
    (h2 : |y 2| < 5 / 2) :
    ∃ r, HasDerivAt (fun t : ℝ => blend ‖y + t • centralField P y‖ *
        flatHeight ((y + t • centralField P y) 2 / 10) +
        (1 - blend ‖y + t • centralField P y‖) * centralHeight (y + t • centralField P y)) r 0 ∧
      (¬(‖y‖ = 1 ∧ polar y ^ 2 = 1) → ¬(‖y‖ = 1 / 2 ∧ |polar y| = edge) → 0 < r) := by
  have hy : y ≠ 0 := norm_pos_iff.1 (by linarith)
  set c := fun t : ℝ => y + t • centralField P y
  have hc : HasDerivAt c (centralField P (c 0)) 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const (centralField P y)).const_add y
  have hc0 : c 0 = y := by simp [c]
  obtain ⟨hs, -⟩ := hasDerivWithinAt_central hc.hasDerivWithinAt (by rwa [hc0])
  have hF := hasDerivAt_centralHeight hc (by rwa [hc0])
  have hz : HasDerivAt (fun t => c t 2)
      (turnSpeed y * (1 - polar y ^ 2) + radialSpeed P y * polar y) 0 := by
    refine ((EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt 0
      hc).congr_deriv ?_
    rw [hc0]
    simp [centralField, polar]
    ring
  have hg := (hasDerivAt_flatHeight (c 0 2 / 10)).comp (0 : ℝ) (hz.div_const 10)
  have hb := (hasDerivAt_blend ‖c 0‖).comp (0 : ℝ) (hasDerivWithinAt_univ.1 hs)
  have hmain := (hb.mul hg).add ((hb.const_sub 1).mul hF)
  rw [hc0] at hmain
  refine ⟨_, hmain.congr_of_eventuallyEq (Eventually.of_forall fun t => rfl), fun hzero hedge => ?_⟩
  simp only [Function.comp_apply, hc0]
  obtain ⟨hRnn, hRpos⟩ := centralRate_nonneg P h1 (by linarith [h2])
  have hden : 0 < (bumpSum (polar y) + 2 * defect y) ^ 2 := pow_pos (centralDenom_pos h1) 2
  have hlam := blend_le_one ‖y‖
  have hlam0 := blend_nonneg ‖y‖
  set G := (2 * (deriv expNegInvGlue (edge + y 2 / 10) * expNegInvGlue (edge - y 2 / 10) +
      deriv expNegInvGlue (edge - y 2 / 10) * expNegInvGlue (edge + y 2 / 10)) +
        2 * bumpSlope (y 2 / 10)) / (bumpSum (y 2 / 10) + 2) ^ 2
  have hG : 0 < G := by
    refine div_pos (add_pos_of_nonneg_of_pos ?_ (mul_pos two_pos (bumpSlope_pos _)))
      (pow_pos (by linarith [bumpSum_pos (y 2 / 10)]) 2)
    have := Shell.deriv_bump_nonneg (edge + y 2 / 10)
    have := Shell.deriv_bump_nonneg (edge - y 2 / 10)
    have := expNegInvGlue.nonneg (edge + y 2 / 10)
    have := expNegInvGlue.nonneg (edge - y 2 / 10)
    positivity
  rcases lt_or_ge ‖y‖ (8 / 5) with hlt | hge
  · have hd0 : deriv blend ‖y‖ = 0 := by
      have : blend =ᶠ[𝓝 ‖y‖] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hlt] with s hs using blend_of_le (le_of_lt hs)
      rw [this.deriv_eq, deriv_const]
    rw [blend_of_le hlt.le, hd0]
    simp only [zero_mul, neg_zero, zero_add, sub_zero, one_mul]
    exact div_pos (hRpos hzero hedge) hden
  · have hv := centralField_two_pos P hge (by linarith [h2])
    have hcross : 0 ≤ deriv blend ‖y‖ * radialSpeed P y *
        (flatHeight (y 2 / 10) - centralHeight y) := by
      rcases eq_or_ne (polar y) 0 with h0 | h0
      · have e : y 2 = 0 := by
          rw [polar, div_eq_zero_iff] at h0
          exact h0.resolve_right (norm_ne_zero_iff.2 hy)
        simp [e, flatHeight, centralHeight, h0, bumpDiff_zero]
      · refine nonneg_of_mul_nonneg_left
          (a := deriv blend ‖y‖ * radialSpeed P y * (flatHeight (y 2 / 10) - centralHeight y))
          ?_ (sq_pos_of_ne_zero h0)
        have := mul_nonneg (mul_nonneg (deriv_blend_nonneg ‖y‖)
          (polar_mul_radialSpeed_nonneg P hge (by linarith [h2])))
            (polar_mul_diff_nonneg hge hn)
        linarith
    rcases hlam0.eq_or_lt with hb0 | hb0
    · rw [← hb0]
      have := div_pos (hRpos hzero hedge) hden
      nlinarith
    · have := div_nonneg hRnn hden.le
      have := mul_pos hb0 (mul_pos hG (div_pos hv (by norm_num : (0 : ℝ) < 10)))
      nlinarith [mul_nonneg (sub_nonneg.2 hlam) (div_nonneg hRnn hden.le)]

/-! ### The holed shell -/

/-- The points of the edges of the three bands. -/
def edges : Set HoledShell :=
  {p | level p.val ^ 2 = 1 ∧ |axial p.val| = edge ∨
    ∃ y ∈ box, point y = p.val ∧ ‖y‖ = 1 / 2 ∧ |polar y| = edge}

theorem spaceField_central (P : Twists) {y : Space} (hy : y ∈ box) (h1 : 1 / 2 ≤ ‖y‖)
    (h2 : |y 2| < 5 / 2) : spaceField P (point y) = fderiv ℝ point y (centralField P y) := by
  rw [spaceField_point P hy h2, chartField_of_ge P (by linarith)]

/-- The zeros of the fields. -/
theorem field_eq_zero_iff (P : Twists) (p : HoledShell) :
    field P p = 0 ↔ level p.val = 0 ∧ axial p.val ^ 2 = 1 ∨
      ∃ y ∈ box, point y = p.val ∧ ‖y‖ = 1 ∧ polar y ^ 2 = 1 := by
  rw [field_eq_zero_iff_space]
  rcases far_or_exists p with h | ⟨y, hy, hp, h1, hn, h2⟩
  · rw [spaceField_of_far P h, meridian_eq_zero_iff P (val_ne_zero p), iff_self_or]
    rintro ⟨y, hy, hp, hy1, -⟩
    have := h (hp ▸ point_mem hy)
    rw [← hp, coord_point hy, hy1] at this
    norm_num at this
  · have hinj : ∀ v, fderiv ℝ point y v = 0 → v = 0 := fun v hv => by
      rw [← fderiv_coord_comp hy v, hv, map_zero]
    rw [← hp, spaceField_central P hy h1 h2]
    constructor
    · intro h
      exact Or.inr ⟨y, hy, rfl, (centralField_eq_zero_iff P h1 (by linarith [h2])).1 (hinj _ h)⟩
    · rintro (⟨-, hz⟩ | ⟨y', hy', he, h'⟩)
      · exfalso
        rw [axial_point hy] at hz
        have := abs_lt.1 h2
        nlinarith
      · obtain rfl : y' = y := by rw [← coord_point hy, ← he, coord_point hy']
        rw [(centralField_eq_zero_iff P h1 (by linarith [h2])).2 h', map_zero]

/-- The height increases along the fields off their zeros and the edges of the bands. -/
theorem mfderiv_height_pos (P : Twists) (p : HoledShell) (hp : p ∉ edges)
    (h0 : field P p ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p (field P p)) := by
  have hf := contDiffAt_spaceHeight p
  have hd : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p (field P p)) =
      fderiv ℝ spaceHeight p.val (spaceField P p.val) := by
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (spaceHeight ∘ val) p (field P p) = _
    rw [mfderiv_comp p (hf.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_val p).mdifferentiableAt (by simp))]
    show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, ℝ) spaceHeight p.val
      (mvfderiv (𝓡∂ 3) val p (field P p)) = _
    rw [mfderiv_eq_fderiv, mvfderiv_field]
    rfl
  rw [hd]
  by_cases hfar : p.val ∈ domain ∧ ‖coord p.val‖ < 39 / 20
  · obtain ⟨hdom, hlt⟩ := hfar
    set y := coord p.val
    have hy : y ∈ box := coord_mem hdom
    have hpy : point y = p.val := point_coord hdom
    have h1 : 1 / 2 ≤ ‖y‖ := half_le_norm_coord p hdom
    have h2 : |y 2| < 5 / 2 := by
      have := PiLp.norm_apply_le y 2
      rw [Real.norm_eq_abs] at this
      linarith
    have hzero : ¬(‖y‖ = 1 ∧ polar y ^ 2 = 1) := fun h =>
      h0 ((field_eq_zero_iff P p).2 (Or.inr ⟨y, hy, hpy, h⟩))
    obtain ⟨r, hr, hpos⟩ := exists_hasDerivAt_mixed P h1 (by linarith) h2
    refine lt_of_lt_of_eq (hpos hzero fun h => hp (Or.inr ⟨y, hy, hpy, h⟩)) ?_
    rw [← hpy] at hf ⊢
    rw [spaceField_central P hy h1 h2]
    have hline : HasDerivAt (fun t : ℝ => y + t • centralField P y) (centralField P y) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (centralField P y)).const_add y
    have h3 := ((hf.differentiableAt (by simp)).hasFDerivAt.comp y
      ((contDiffAt_point hy).differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq
        (0 : ℝ) hline (by simp)
    refine hr.unique (h3.congr_of_eventuallyEq ?_)
    have hcont : Tendsto (fun t : ℝ => y + t • centralField P y) (𝓝 0) (𝓝 y) :=
      Continuous.tendsto' (by fun_prop) 0 y (by simp)
    filter_upwards [hcont.eventually ((isOpen_box.inter (isOpen_lt
      (EuclideanSpace.proj (2 : Fin 3) : Space →L[ℝ] ℝ).continuous.abs
        continuous_const)).mem_nhds ⟨hy, lt_trans h2 (by norm_num : (5 / 2 : ℝ) < 5)⟩)] with t ht
    exact (spaceHeight_point ht.1 (le_of_lt ht.2)).symm
  · have hfar' : p.val ∈ domain → 39 / 20 ≤ ‖coord p.val‖ := fun h =>
      not_lt.1 fun h' => hfar ⟨h, h'⟩
    have hfar'' : p.val ∈ domain → 19 / 10 ≤ ‖coord p.val‖ := fun h => by linarith [hfar' h]
    have hev : spaceHeight =ᶠ[𝓝 p.val] Shell.ambientHeight := by
      have hK : IsClosed (point '' Metric.closedBall (0 : Space) (19 / 10)) :=
        ((isCompact_closedBall 0 _).image_of_continuousOn fun z hz =>
          (contDiffAt_point (closedBall_subset_box
            (Metric.closedBall_subset_closedBall (by norm_num) hz))).continuousAt.continuousWithinAt
          ).isClosed
      have hnot : p.val ∉ point '' Metric.closedBall (0 : Space) (19 / 10) := by
        rintro ⟨z, hz, he⟩
        have hzb := closedBall_subset_box (Metric.closedBall_subset_closedBall (by norm_num) hz)
        have := hfar' (he ▸ point_mem hzb)
        rw [← he, coord_point hzb] at this
        linarith [mem_closedBall_zero_iff.1 hz]
      filter_upwards [hK.isOpen_compl.mem_nhds hnot] with x hx
      refine spaceHeight_of_far fun h => not_lt.1 fun hlt => hx ?_
      exact ⟨coord x, mem_closedBall_zero_iff.2 hlt.le, point_coord h⟩
    rw [hev.fderiv_eq, spaceField_of_far P hfar'']
    set S := levelSpeed P p.val
    have hx := val_ne_zero p
    have hc : HasDerivAt (fun t : ℝ => p.val + t • meridian S p.val) (meridian S p.val) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (meridian S p.val)).const_add p.val
    have h2 := hasDerivAt_shellHeight (c := fun t : ℝ => p.val + t • meridian S p.val) (t := 0)
      (S := S) (by simpa using hc) (by simpa using val_mem_shell p) (by simpa using hx)
    have h3 := (((Shell.contDiffAt_ambientHeight (Shell.mk _ (val_mem_shell p))).differentiableAt
      (by simp)).hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
    refine lt_of_lt_of_eq ?_ (h2.unique h3)
    simp only [zero_smul, add_zero]
    refine div_pos (Shell.heightRate_pos (sq_level_le p) (Shell.axial_sq_le_one hx)
      (capWeight_mul_levelSpeed P p.val) (fun hl he => hp (Or.inl ⟨hl, he⟩)) fun hz hl => ?_)
      (pow_pos (Shell.heightDenom_pos (val_mem_shell p)) 2)
    exact h0 ((field_eq_zero_iff P p).2 (Or.inl ⟨hl, hz⟩))

end Sutured.HoledShell
