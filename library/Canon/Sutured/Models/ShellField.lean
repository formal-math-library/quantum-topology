/-
Gradient-like fields on the shell with one zero of index one and one of index two.
-/
import Canon.Sutured.Models.ShellManifold
import Canon.Sutured.Models.ShellProfiles

/-!
# Fields on the shell

For real numbers `a` and `b` the field `Sutured.Shell.field a b` moves the direction of a point
towards the north pole at the speed of the gradient of the axial coordinate `z`; its level moves
outwards above the bands, inwards below them, and between them it is twisted at a rate that is
`a cos θ + b` times the speed of `Sutured.Shell.turn z`, `θ` the longitude.  Its two zeros are the
poles of the middle sphere, and the height `Sutured.Shell.height`, which does not depend on `a`
and `b`, increases along all these fields.

## Main definitions

* `Sutured.Shell.ambientField`, `Sutured.Shell.field`: the fields in space and on the shell.
* `Sutured.Shell.height`: the height.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Set Filter Manifold

noncomputable section

namespace Sutured.Shell

/-- The `i`-th coordinate of the direction of a point. -/
def dirCoord (i : Fin 3) (x : Space) : ℝ := x i / ‖x‖

/-- The axial coordinate of a point: the height of its direction. -/
def axial (x : Space) : ℝ := dirCoord 2 x

theorem sum_dirCoord_sq {x : Space} (hx : x ≠ 0) :
    dirCoord 0 x ^ 2 + dirCoord 1 x ^ 2 + axial x ^ 2 = 1 := by
  have h : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [sq_abs]
  simp only [axial, dirCoord, div_pow, ← add_div]
  rw [← h, div_self (pow_ne_zero _ (norm_ne_zero_iff.2 hx))]

theorem axial_sq_le_one {x : Space} (hx : x ≠ 0) : axial x ^ 2 ≤ 1 := by
  nlinarith [sum_dirCoord_sq hx, sq_nonneg (dirCoord 0 x), sq_nonneg (dirCoord 1 x)]

theorem contDiffAt_dirCoord (i : Fin 3) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (dirCoord i) x :=
  ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.contDiffAt).div (contDiffAt_norm ℝ hx)
    (norm_ne_zero_iff.2 hx)

theorem contDiffAt_axial {x : Space} (hx : x ≠ 0) : ContDiffAt ℝ ∞ axial x :=
  contDiffAt_dirCoord 2 hx

/-- The rate at which the twisted fields move the level between the bands. -/
def twistRate (a b : ℝ) (x : Space) : ℝ :=
  a * dirCoord 0 x * sideTwist (axial x) + b * deriv turn (axial x) * (1 - axial x ^ 2)

/-- The rate at which the field moves the level. -/
def levelRate (a b : ℝ) (x : Space) : ℝ :=
  level x * push (axial x) + (1 - level x ^ 2) * twistRate a b x

/-- The field in space. -/
def ambientField (a b : ℝ) (x : Space) : Space :=
  ‖x‖ • EuclideanSpace.single 2 1 + (levelRate a b x / (2 * ‖x‖ ^ 2) - axial x) • x

theorem contDiffAt_levelRate (a b : ℝ) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (levelRate a b) x := by
  have hz := contDiffAt_axial hx
  have hl : ContDiffAt ℝ ∞ level x := contDiff_level.contDiffAt
  exact (hl.mul (contDiff_push.contDiffAt.comp x hz)).add
    ((contDiffAt_const.sub (hl.pow 2)).mul
      (((contDiffAt_const.mul (contDiffAt_dirCoord 0 hx)).mul
          (contDiff_sideTwist.contDiffAt.comp x hz)).add
        ((contDiffAt_const.mul (contDiff_deriv_turn.contDiffAt.comp x hz)).mul
          (contDiffAt_const.sub (hz.pow 2)))))

theorem contDiffAt_ambientField (a b : ℝ) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (ambientField a b) x :=
  ((contDiffAt_norm ℝ hx).smul contDiffAt_const).add
    ((((contDiffAt_levelRate a b hx).div
        (contDiffAt_const.mul ((contDiffAt_norm ℝ hx).pow 2))
        (mul_ne_zero two_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hx)))).sub
      (contDiffAt_axial hx)).smul contDiffAt_id)

/-- The field on the shell. -/
def field (a b : ℝ) (p : Shell) : TangentSpace (𝓡∂ 3) p :=
  vector (ambientField a b) p

theorem contMDiff_field (a b : ℝ) :
    ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞
      (fun p => (⟨p, field a b p⟩ : TangentBundle (𝓡∂ 3) Shell)) :=
  contMDiff_vector fun _ hx => contDiffAt_ambientField a b hx

theorem mvfderiv_field (a b : ℝ) (p : Shell) :
    mvfderiv (𝓡∂ 3) val p (field a b p) = ambientField a b p.val :=
  mvfderiv_vector _ p

theorem inner_ambientField (a b : ℝ) {x : Space} (hx : x ≠ 0) :
    ⟪x, ambientField a b x⟫ = levelRate a b x / 2 := by
  have h := norm_ne_zero_iff.2 hx
  simp only [ambientField, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    EuclideanSpace.inner_single_right, axial, dirCoord, one_mul, conj_trivial]
  field_simp
  ring

theorem ambientField_apply (a b : ℝ) (x : Space) (i : Fin 3) :
    ambientField a b x i =
      ‖x‖ * (if i = 2 then 1 else 0) + (levelRate a b x / (2 * ‖x‖ ^ 2) - axial x) * x i := by
  simp [ambientField, PiLp.single_apply]

section Along

variable {a b : ℝ} {c : ℝ → Space} {t : ℝ}

theorem hasDerivWithinAt_level {s : Set ℝ} (hc : HasDerivWithinAt c (ambientField a b (c t)) s t)
    (h0 : c t ≠ 0) :
    HasDerivWithinAt (fun r => level (c r)) (levelRate a b (c t)) s t := by
  refine (hc.norm_sq.sub_const 2).congr_deriv ?_
  rw [inner_ambientField a b h0]
  ring

theorem hasDerivWithinAt_dirCoord {s : Set ℝ} (hc : HasDerivWithinAt c (ambientField a b (c t)) s t)
    (h0 : c t ≠ 0) (i : Fin 3) :
    HasDerivWithinAt (fun r => dirCoord i (c r))
      ((if i = 2 then 1 else 0) - axial (c t) * dirCoord i (c t)) s t := by
  have hn := norm_ne_zero_iff.2 h0
  have hpos : 0 < ‖c t‖ := norm_pos_iff.2 h0
  have h1 : HasDerivWithinAt (fun r => c r i) (ambientField a b (c t) i) s t :=
    (EuclideanSpace.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hc
  have h2 : HasDerivWithinAt (fun r => ‖c r‖) (levelRate a b (c t) / (2 * ‖c t‖)) s t := by
    have h := hc.norm_sq.sqrt (pow_ne_zero _ hn)
    simp only [Real.sqrt_sq (norm_nonneg _), inner_ambientField a b h0] at h
    exact h.congr_deriv (by ring)
  refine (h1.div h2 hn).congr_deriv ?_
  rw [ambientField_apply]
  simp only [dirCoord, axial]
  field_simp
  ring

theorem hasDerivWithinAt_axial {s : Set ℝ} (hc : HasDerivWithinAt c (ambientField a b (c t)) s t)
    (h0 : c t ≠ 0) :
    HasDerivWithinAt (fun r => axial (c r)) (1 - axial (c t) ^ 2) s t := by
  refine (hasDerivWithinAt_dirCoord hc h0 2).congr_deriv ?_
  simp [axial]
  ring

end Along

theorem twistRate_eq_zero {a b : ℝ} {x : Space} (hx : 1 / 2 ≤ |axial x|) :
    twistRate a b x = 0 := by
  simp [twistRate, sideTwist_eq_zero hx, deriv_turn_eq_zero hx]

theorem capWeight_mul_twistRate (a b : ℝ) (x : Space) :
    capWeight (axial x) * twistRate a b x = 0 := by
  rcases le_total (1 / 2) |axial x| with h | h
  · simp [twistRate_eq_zero h]
  · simp [capWeight_of_abs_le_half h]

theorem ambientField_eq_zero_iff (a b : ℝ) {x : Space} (hx : x ≠ 0) :
    ambientField a b x = 0 ↔ level x = 0 ∧ x 0 = 0 ∧ x 1 = 0 := by
  have hn := norm_ne_zero_iff.2 hx
  have hd := sum_dirCoord_sq hx
  constructor
  · intro h
    have hl : levelRate a b x = 0 := by
      have := inner_ambientField a b hx
      rw [h, inner_zero_right] at this
      linarith
    have h0 := congrArg (fun v : Space => v 0) h
    have h1 := congrArg (fun v : Space => v 1) h
    have h2 := congrArg (fun v : Space => v 2) h
    simp only [ambientField_apply, hl, zero_div, zero_sub, PiLp.zero_apply,
      show (0 : Fin 3) ≠ 2 from by decide, show (1 : Fin 3) ≠ 2 from by decide, if_false,
      if_true, mul_zero, mul_one, zero_add] at h0 h1 h2
    have hz : axial x ^ 2 = 1 := by
      have h2' : ‖x‖ = axial x * x 2 := by linarith
      rw [show x 2 = axial x * ‖x‖ by rw [axial, dirCoord, div_mul_cancel₀ _ hn]] at h2'
      exact mul_right_cancel₀ hn (by linarith : axial x ^ 2 * ‖x‖ = 1 * ‖x‖)
    have hz1 : axial x ≠ 0 := fun h => by rw [h] at hz; norm_num at hz
    refine ⟨?_, (mul_eq_zero.1 h0).resolve_left (neg_ne_zero.2 hz1),
      (mul_eq_zero.1 h1).resolve_left (neg_ne_zero.2 hz1)⟩
    have habs : |axial x| = 1 := abs_eq_abs.2 (sq_eq_one_iff.1 hz) |>.trans abs_one
    rw [levelRate, twistRate_eq_zero (by rw [habs]; norm_num), mul_zero, add_zero] at hl
    refine (mul_eq_zero.1 hl).resolve_right ?_
    rcases sq_eq_one_iff.1 hz with h | h
    · rw [h, push_of_le (by norm_num)]; norm_num
    · rw [h, push_of_le_neg (by norm_num)]; norm_num
  · rintro ⟨hl, h0, h1⟩
    have hz : axial x ^ 2 = 1 := by
      simpa [dirCoord, h0, h1] using hd
    have habs : |axial x| = 1 := abs_eq_abs.2 (sq_eq_one_iff.1 hz) |>.trans abs_one
    have hS : levelRate a b x = 0 := by
      rw [levelRate, twistRate_eq_zero (by rw [habs]; norm_num), hl]
      ring
    ext i
    rw [ambientField_apply, hS]
    fin_cases i
    · simp [h0]
    · simp [h1]
    · have : x 2 = axial x * ‖x‖ := by rw [axial, dirCoord, div_mul_cancel₀ _ hn]
      simp only [Fin.reduceFinMk, if_true, zero_div, zero_sub, PiLp.zero_apply, this]
      linear_combination (-‖x‖) * hz

/-- The pole of the middle sphere at `σ = ±1`. -/
def polePoint (σ : ℝ) : Space := (σ * Real.sqrt 2) • EuclideanSpace.single 2 1

theorem norm_sq_polePoint {σ : ℝ} (hσ : σ ^ 2 = 1) : ‖polePoint σ‖ ^ 2 = 2 := by
  simp [polePoint, norm_smul, mul_pow, sq_abs, hσ]

theorem level_polePoint {σ : ℝ} (hσ : σ ^ 2 = 1) : level (polePoint σ) = 0 := by
  simp [level, norm_sq_polePoint hσ]

theorem polePoint_mem {σ : ℝ} (hσ : σ ^ 2 = 1) : polePoint σ ∈ carrier := by
  simp [carrier, gauge, level_polePoint hσ]

/-- The zero of index one. -/
def southPole : Shell := mk (polePoint (-1)) (polePoint_mem (by norm_num))

/-- The zero of index two. -/
def northPole : Shell := mk (polePoint 1) (polePoint_mem (by norm_num))

theorem field_eq_zero_iff (a b : ℝ) (p : Shell) :
    field a b p = 0 ↔ p = southPole ∨ p = northPole := by
  have hp : p.val ≠ 0 := norm_ne_zero_iff.1 (norm_val_pos p).ne'
  have h : field a b p = 0 ↔ ambientField a b p.val = 0 := by
    rw [← mvfderiv_field]
    exact ((bijective_mvfderiv_val p).1.eq_iff' (map_zero _)).symm
  rw [h, ambientField_eq_zero_iff a b hp]
  constructor
  · rintro ⟨hl, h0, h1⟩
    have h2 : (p.val 2) ^ 2 = 2 := by
      have hn := EuclideanSpace.norm_sq_eq (𝕜 := ℝ) p.val
      simp [Fin.sum_univ_three, h0, h1, sq_abs] at hn
      unfold level at hl
      linarith
    have hs : p.val 2 = Real.sqrt 2 ∨ p.val 2 = -Real.sqrt 2 :=
      sq_eq_sq_iff_eq_or_eq_neg.1 (h2.trans (Real.sq_sqrt (by norm_num)).symm)
    refine hs.symm.imp (fun h => ?_) fun h => ?_ <;>
      (refine ext ?_; ext i; fin_cases i <;>
        simp [southPole, northPole, polePoint, h0, h1, h])
  · rintro (rfl | rfl) <;>
      exact ⟨level_polePoint (by norm_num), by simp [southPole, northPole, polePoint],
        by simp [southPole, northPole, polePoint]⟩

/-- The function with positive values on the upper side of the bands, minus that of the lower. -/
def bumpDiff (z : ℝ) : ℝ := expNegInvGlue (edge + z) - expNegInvGlue (edge - z)

/-- The sum of the two bumps and twice the distance from the caps. -/
def heightDenom (s z : ℝ) : ℝ :=
  expNegInvGlue (edge + z) + expNegInvGlue (edge - z) + 2 * (1 - s ^ 2 * capWeight z)

/-- The height, in space. -/
def ambientHeight (x : Space) : ℝ := bumpDiff (axial x) / heightDenom (level x) (axial x)

/-- The height on the shell. -/
def height (p : Shell) : ℝ := ambientHeight p.val

theorem sq_level_mul_capWeight_le {x : Space} (hx : x ∈ carrier) :
    level x ^ 2 * capWeight (axial x) ≤ 1 := by
  have hs : level x ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).2 (abs_level_le hx)
  nlinarith [capWeight_le_one (axial x), capWeight_nonneg (axial x)]

theorem heightDenom_pos {x : Space} (hx : x ∈ carrier) :
    0 < heightDenom (level x) (axial x) := by
  have h := sq_level_mul_capWeight_le hx
  have h1 := expNegInvGlue.nonneg (edge + axial x)
  have h2 := expNegInvGlue.nonneg (edge - axial x)
  rcases le_total (axial x) 0 with hz | hz
  · have := expNegInvGlue.pos_of_pos (show 0 < edge - axial x by linarith [edge_pos])
    unfold heightDenom; linarith
  · have := expNegInvGlue.pos_of_pos (show 0 < edge + axial x by linarith [edge_pos])
    unfold heightDenom; linarith

theorem abs_bumpDiff_le {x : Space} (hx : x ∈ carrier) :
    |bumpDiff (axial x)| ≤ heightDenom (level x) (axial x) := by
  have h := sq_level_mul_capWeight_le hx
  have h1 := expNegInvGlue.nonneg (edge + axial x)
  have h2 := expNegInvGlue.nonneg (edge - axial x)
  rw [bumpDiff, heightDenom, abs_le]
  constructor <;> linarith

theorem height_mem_Icc (p : Shell) : height p ∈ Icc (-1 : ℝ) 1 := by
  have := abs_le.1 (abs_bumpDiff_le (val_mem p))
  exact ⟨by rw [height, ambientHeight, le_div_iff₀ (heightDenom_pos (val_mem p))]; linarith [this.1],
    by rw [height, ambientHeight, div_le_one (heightDenom_pos (val_mem p))]; linarith [this.2]⟩

theorem contDiffAt_ambientHeight (p : Shell) : ContDiffAt ℝ ∞ ambientHeight p.val := by
  have hz := contDiffAt_axial (norm_ne_zero_iff.1 (norm_val_pos p).ne')
  have hb : ContDiff ℝ ∞ expNegInvGlue := expNegInvGlue.contDiff
  have hp := hb.contDiffAt.comp p.val ((contDiffAt_const (c := edge)).add hz)
  have hm := hb.contDiffAt.comp p.val ((contDiffAt_const (c := edge)).sub hz)
  refine (hp.sub hm).div ((hp.add hm).add (contDiffAt_const.mul
    (contDiffAt_const.sub ((contDiff_level.contDiffAt.pow 2).mul
      (contDiff_capWeight.contDiffAt.comp p.val hz))))) ?_
  exact (heightDenom_pos (val_mem p)).ne'

theorem contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ height := fun p =>
  (contDiffAt_ambientHeight p).contMDiffAt.comp p (contMDiff_val p)

theorem height_eq_zero_iff (p : Shell) : height p = 0 ↔ axial p.val = 0 := by
  rw [height, ambientHeight, div_eq_zero_iff, or_iff_left (heightDenom_pos (val_mem p)).ne', bumpDiff,
    sub_eq_zero]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rcases lt_trichotomy (axial p.val) 0 with h0 | h0 | h0
  · have := bump_lt (neg_pos.2 h0)
    rw [sub_neg_eq_add, ← sub_eq_add_neg] at this
    linarith
  · exact h0
  · linarith [bump_lt h0]

theorem height_pos {p : Shell} (h : 0 < axial p.val) : 0 < height p :=
  div_pos (sub_pos.2 (bump_lt h)) (heightDenom_pos (val_mem p))

theorem height_neg {p : Shell} (h : axial p.val < 0) : height p < 0 := by
  refine div_neg_of_neg_of_pos (sub_neg.2 ?_) (heightDenom_pos (val_mem p))
  have := bump_lt (neg_pos.2 h)
  rwa [sub_neg_eq_add, ← sub_eq_add_neg] at this

/-- The numerator of the rate of change of `bumpDiff z / heightDenom s z` when `z` moves at the
speed `1 - z²` and `s` at the speed `S`. -/
def heightRate (s z S : ℝ) : ℝ :=
  (deriv expNegInvGlue (edge + z) + deriv expNegInvGlue (edge - z)) * (1 - z ^ 2) *
      heightDenom s z -
    bumpDiff z * ((deriv expNegInvGlue (edge + z) - deriv expNegInvGlue (edge - z)) * (1 - z ^ 2) -
      2 * (2 * s * S * capWeight z + s ^ 2 * (deriv capWeight z * (1 - z ^ 2))))

/-- Away from the edges of the caps and the poles of the middle sphere the numerator is positive
when, where the weight is not zero, the level moves at the speed `s * push z`. -/
theorem heightRate_pos {s z S : ℝ} (hs : s ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1)
    (hS : capWeight z * S = capWeight z * (s * push z))
    (hedge : s ^ 2 = 1 → |z| ≠ edge) (hpole : z ^ 2 = 1 → s ≠ 0) :
    0 < heightRate s z S := by
  have hgoal : heightRate s z S =
      (1 - z ^ 2) * (2 * (deriv expNegInvGlue (edge + z) * expNegInvGlue (edge - z) +
          deriv expNegInvGlue (edge - z) * expNegInvGlue (edge + z)) +
        2 * (1 - s ^ 2 * capWeight z) *
          (deriv expNegInvGlue (edge + z) + deriv expNegInvGlue (edge - z))) +
      4 * (s ^ 2 * capWeight z) * (bumpDiff z * push z) +
      2 * s ^ 2 * (1 - z ^ 2) * (bumpDiff z * deriv capWeight z) := by
    simp only [heightRate, heightDenom, bumpDiff]
    linear_combination 4 * s * (expNegInvGlue (edge + z) - expNegInvGlue (edge - z)) * hS
  rw [hgoal]
  have hm0 := capWeight_nonneg z
  have hm1 := capWeight_le_one z
  have hR : 0 ≤ 1 - s ^ 2 * capWeight z := by nlinarith [sq_nonneg s]
  have hmu : 0 ≤ z * deriv capWeight z := mul_deriv_capWeight_nonneg z
  have hsign : 0 ≤ bumpDiff z * push z ∧ 0 ≤ bumpDiff z * deriv capWeight z ∧
      (edge < |z| → 0 < bumpDiff z * push z) := by
    rcases lt_trichotomy z 0 with h | h | h
    · have h2 := bump_lt (neg_pos.2 h)
      rw [sub_neg_eq_add, ← sub_eq_add_neg] at h2
      have h3 : bumpDiff z < 0 := sub_neg.2 h2
      refine ⟨mul_nonneg_of_nonpos_of_nonpos h3.le (push_nonpos h.le),
        mul_nonneg_of_nonpos_of_nonpos h3.le (by nlinarith), fun he => ?_⟩
      rw [abs_of_neg h] at he
      exact mul_pos_of_neg_of_neg h3 (push_neg_of_lt (by linarith))
    · simp [bumpDiff, h, not_lt.2 edge_pos.le]
    · have h3 : 0 < bumpDiff z := sub_pos.2 (bump_lt h)
      refine ⟨mul_nonneg h3.le ?_, mul_nonneg h3.le (by nlinarith), fun he => ?_⟩
      · have := push_nonpos (z := -z) (by linarith)
        rw [push_neg] at this
        linarith
      · rw [abs_of_pos h] at he
        exact mul_pos h3 (push_pos he)
  have hP' := deriv_bump_nonneg (edge + z)
  have hQ' := deriv_bump_nonneg (edge - z)
  have hP := expNegInvGlue.nonneg (edge + z)
  have hQ := expNegInvGlue.nonneg (edge - z)
  have hT1 : 0 ≤ (1 - z ^ 2) * (2 * (deriv expNegInvGlue (edge + z) * expNegInvGlue (edge - z) +
      deriv expNegInvGlue (edge - z) * expNegInvGlue (edge + z)) +
        2 * (1 - s ^ 2 * capWeight z) *
          (deriv expNegInvGlue (edge + z) + deriv expNegInvGlue (edge - z))) :=
    mul_nonneg (by linarith) (by positivity)
  have hT3 : 0 ≤ 2 * s ^ 2 * (1 - z ^ 2) * (bumpDiff z * deriv capWeight z) :=
    mul_nonneg (mul_nonneg (by positivity) (by linarith)) hsign.2.1
  have hT2 : 0 ≤ 4 * (s ^ 2 * capWeight z) * (bumpDiff z * push z) :=
    mul_nonneg (by positivity) hsign.1
  by_cases hA : z ^ 2 < 1 ∧ 0 < 1 - s ^ 2 * capWeight z
  · have : 0 < deriv expNegInvGlue (edge + z) + deriv expNegInvGlue (edge - z) := by
      rcases le_total z 0 with h | h
      · exact add_pos_of_nonneg_of_pos hP' (deriv_bump_pos (by linarith [edge_pos]))
      · exact add_pos_of_pos_of_nonneg (deriv_bump_pos (by linarith [edge_pos])) hQ'
    have : 0 < (1 - z ^ 2) * (2 * (deriv expNegInvGlue (edge + z) * expNegInvGlue (edge - z) +
        deriv expNegInvGlue (edge - z) * expNegInvGlue (edge + z)) +
          2 * (1 - s ^ 2 * capWeight z) *
            (deriv expNegInvGlue (edge + z) + deriv expNegInvGlue (edge - z))) :=
      mul_pos (by linarith [hA.1]) (add_pos_of_nonneg_of_pos (by positivity)
        (mul_pos (by linarith [hA.2]) this))
    linarith
  · have hcase : 0 < s ^ 2 * capWeight z ∧ edge < |z| := by
      by_cases hzz : z ^ 2 < 1
      · have hR0 : s ^ 2 * capWeight z = 1 := by
          have : ¬ 0 < 1 - s ^ 2 * capWeight z := fun h => hA ⟨hzz, h⟩
          linarith
        have hmu1 : capWeight z = 1 := by nlinarith [sq_nonneg s]
        refine ⟨by linarith, lt_of_le_of_ne (capWeight_eq_one hmu1) (Ne.symm ?_)⟩
        exact hedge (by rw [hmu1, mul_one] at hR0; exact hR0)
      · have h1 : z ^ 2 = 1 := le_antisymm hz (not_lt.1 hzz)
        have habs : |z| = 1 := abs_eq_abs.2 (sq_eq_one_iff.1 h1) |>.trans abs_one
        have he : edge < |z| := by rw [habs]; linarith [edge_lt]
        refine ⟨?_, he⟩
        rw [capWeight_of_edge_le he.le, mul_one]
        exact pow_two_pos_of_ne_zero (hpole h1)
    have : 0 < 4 * (s ^ 2 * capWeight z) * (bumpDiff z * push z) :=
      mul_pos (mul_pos four_pos hcase.1) (hsign.2.2 hcase.2)
    linarith

/-- The rate of change of the height along the field. -/
theorem hasDerivAt_ambientHeight {a b : ℝ} {c : ℝ → Space} {t : ℝ}
    (hc : HasDerivAt c (ambientField a b (c t)) t) (hmem : c t ∈ carrier) (h0 : c t ≠ 0) :
    HasDerivAt (fun r => ambientHeight (c r))
      (heightRate (level (c t)) (axial (c t)) (levelRate a b (c t)) /
        heightDenom (level (c t)) (axial (c t)) ^ 2) t := by
  have hdl := hasDerivWithinAt_univ.1 (hasDerivWithinAt_level hc.hasDerivWithinAt h0)
  have hdz := hasDerivWithinAt_univ.1 (hasDerivWithinAt_axial hc.hasDerivWithinAt h0)
  have hE : ∀ w, HasDerivAt expNegInvGlue (deriv expNegInvGlue w) w := fun w =>
    ((expNegInvGlue.contDiff (n := 1)).differentiable (by simp) w).hasDerivAt
  have hp := (hE (edge + axial (c t))).comp t (hdz.const_add edge)
  have hm := (hE (edge - axial (c t))).comp t (hdz.const_sub edge)
  have hw := (contDiff_capWeight.differentiable (by simp) (axial (c t))).hasDerivAt.comp t hdz
  have hq := (hp.sub hm).div ((hp.add hm).add (((hdl.pow 2).mul hw).const_sub 1 |>.const_mul 2))
    (heightDenom_pos hmem).ne'
  refine hq.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Function.comp_apply,
    Nat.cast_ofNat, Nat.reduceSub, pow_one, heightRate, heightDenom, bumpDiff]
  ring

/-- The height increases along the fields except at the edges of the caps and at the zeros. -/
theorem mfderiv_height_field_pos (a b : ℝ) (p : Shell)
    (hedge : level p.val ^ 2 = 1 → |axial p.val| ≠ edge) (h0 : field a b p ≠ 0) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p (field a b p)) := by
  have hx : p.val ≠ 0 := norm_ne_zero_iff.1 (norm_val_pos p).ne'
  have hf := contDiffAt_ambientHeight p
  have h1 : (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) height p (field a b p)) =
      fderiv ℝ ambientHeight p.val (ambientField a b p.val) := by
    show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (ambientHeight ∘ val) p (field a b p) = _
    rw [mfderiv_comp p (hf.contMDiffAt.mdifferentiableAt (by simp))
      ((contMDiff_val p).mdifferentiableAt (by simp))]
    show mfderiv 𝓘(ℝ, Space) 𝓘(ℝ, ℝ) ambientHeight p.val
      (mvfderiv (𝓡∂ 3) val p (field a b p)) = _
    rw [mfderiv_eq_fderiv, mvfderiv_field]
    rfl
  rw [h1]
  have hc : HasDerivAt (fun t : ℝ => p.val + t • ambientField a b p.val)
      (ambientField a b p.val) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ambientField a b p.val)).const_add p.val
  have h2 := hasDerivAt_ambientHeight (c := fun t : ℝ => p.val + t • ambientField a b p.val)
    (t := 0) (a := a) (b := b) (by simpa using hc) (by simpa using (val_mem p)) (by simpa using hx)
  have h3 : HasDerivAt (fun t : ℝ => ambientHeight (p.val + t • ambientField a b p.val))
      (fderiv ℝ ambientHeight p.val (ambientField a b p.val)) 0 :=
    (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hc (by simp)
  rw [h3.unique h2]
  simp only [zero_smul, add_zero]
  refine div_pos (heightRate_pos ((sq_le_one_iff_abs_le_one _).2 (abs_level_val_le p))
    (axial_sq_le_one hx) ?_ hedge ?_) (pow_pos (heightDenom_pos (val_mem p)) 2)
  · have h := capWeight_mul_twistRate a b p.val
    rw [levelRate]
    linear_combination (1 - level p.val ^ 2) * h
  · intro hz hl
    apply h0
    have hd := sum_dirCoord_sq hx
    have hu0 : dirCoord 0 p.val = 0 := by nlinarith [sq_nonneg (dirCoord 1 p.val)]
    have hu1 : dirCoord 1 p.val = 0 := by nlinarith [sq_nonneg (dirCoord 0 p.val)]
    have hn := norm_ne_zero_iff.2 hx
    apply (bijective_mvfderiv_val p).1
    rw [mvfderiv_field, map_zero, ambientField_eq_zero_iff a b hx]
    exact ⟨hl, (div_eq_zero_iff.1 hu0).resolve_right hn, (div_eq_zero_iff.1 hu1).resolve_right hn⟩

end Sutured.Shell
