import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.EncircledDrawing
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.Model.BoxGraph
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.Johnson.SphereHandle.Knot

/-!
# The circle of a box turned into the plane of the drawing

The circle in the middle slice of a box passes the legs of the last points in front below and
behind above. It is turned, off the graph, into a circle that leans over from the bottom left to
the top right and passes in front above and behind below, with a framing to the left of it in the
plane of the drawing.

## Main definitions

* `Canon.JohnsonModel.tiltedCircle`, `Canon.JohnsonModel.tiltedLink`

## Main results

* `Canon.JohnsonModel.exists_tiltedLink_isIsotopic`: the graph with the circle of the box is
  isotopic to the graph with the leaning one.
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff

namespace Canon.JohnsonModel

open StandardSurface (Space)
open Skein.RibbonExamples (framedPoint)
open SphereHandle (boxKnot boxTube)

universe u v

variable (mid w : ℝ)

/-! ### The family of circles -/

/-- How far the leaning circle is shifted along the legs. -/
def shift (t : ℝ) : ℝ :=
  (4 * cos (2 * π * t) - 3 * sin (2 * π * t)) / 250 - boxRise (sin (2 * π * t))

/-- The circle shifted along the legs by the part `σ`. -/
def turningCircle (σ t : ℝ) : Space :=
  !₂[mid + 3 / 2 * w * boxSpan (cos (2 * π * t)),
    3 / 10 + σ * shift t + boxRise (sin (2 * π * t)), Layout.lift (3 / 10 + σ * shift t)]

/-- The leaning circle. -/
def tiltedCircle : ℝ → Space := turningCircle mid w 1

/-- The derivative of `boxSpan`. -/
def spanSlope (c : ℝ) : ℝ := 5 / 16 / (√(5 / 16 + c ^ 2) * (5 / 16 + c ^ 2))

/-- The derivative of `boxRise`. -/
def riseSlope (s : ℝ) : ℝ := 3 / 40 * (1 / (√(1 + s ^ 2) * (1 + s ^ 2)))

lemma spanSlope_pos (c : ℝ) : 0 < spanSlope c := by unfold spanSlope; positivity

lemma riseSlope_pos (s : ℝ) : 0 < riseSlope s := by unfold riseSlope; positivity

lemma hasDerivAt_boxSpan (c : ℝ) : HasDerivAt boxSpan (spanSlope c) c :=
  (ratio_facts (by norm_num) c).2

lemma hasDerivAt_boxRise (s : ℝ) : HasDerivAt boxRise (riseSlope s) s :=
  (ratio_facts one_pos s).2.const_mul (3 / 40)

lemma contDiff_ratio {c : ℝ} (hc : 0 < c) : ContDiff ℝ ∞ fun t : ℝ => t / √(c + t ^ 2) :=
  contDiff_id.div ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun t => by positivity)
    fun t => (Real.sqrt_pos.2 (by positivity)).ne'

lemma contDiff_boxSpan : ContDiff ℝ ∞ boxSpan := contDiff_ratio (by norm_num)

lemma contDiff_boxRise : ContDiff ℝ ∞ boxRise := contDiff_const.mul (contDiff_ratio one_pos)

lemma contDiff_shift : ContDiff ℝ ∞ shift :=
  (((contDiff_const.mul (by fun_prop)).sub (contDiff_const.mul (by fun_prop))).div_const _).sub
    (contDiff_boxRise.comp (by fun_prop))

lemma contDiff_turningCircle : ContDiff ℝ ∞ fun p : ℝ × ℝ => turningCircle mid w p.1 p.2 := by
  have h : ContDiff ℝ ∞ fun p : ℝ × ℝ => 3 / 10 + p.1 * shift p.2 :=
    contDiff_const.add (contDiff_fst.mul (contDiff_shift.comp contDiff_snd))
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i
  · exact contDiff_const.add (contDiff_const.mul (contDiff_boxSpan.comp (by fun_prop)))
  · exact h.add (contDiff_boxRise.comp (by fun_prop))
  · exact Layout.contDiff_lift.comp h

lemma contDiff_turningCircle_curve (σ : ℝ) : ContDiff ℝ ∞ (turningCircle mid w σ) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (σ, t) := contDiff_const.prodMk contDiff_id
  simpa only [Function.comp_def] using! (contDiff_turningCircle mid w).comp h

lemma abs_shift_lt (t : ℝ) : |shift t| < 3 / 40 := by
  set c := cos (2 * π * t) with hc
  set s := sin (2 * π * t) with hs
  have h := sin_sq_add_cos_sq (2 * π * t)
  rw [← hc, ← hs] at h
  have h1 : |(4 * c - 3 * s) / 250| ≤ 1 / 50 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (3 * c + 4 * s), sq_nonneg (4 * c - 3 * s - 5),
      sq_nonneg (4 * c - 3 * s + 5)]
  have h2 : |boxRise s| ≤ 27 / 500 := by
    have hp : 0 < √(1 + s ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hs2 : √(1 + s ^ 2) ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
    rw [boxRise, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 40), abs_div, abs_of_pos hp]
    have : |s| / √(1 + s ^ 2) ≤ 18 / 25 := by
      rw [div_le_iff₀ hp]
      nlinarith [sq_abs s, abs_nonneg s, sq_nonneg c]
    linarith
  rw [shift, ← hc, ← hs]
  exact (abs_sub _ _).trans_lt (by linarith)

lemma deriv_lift_shift_pos {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    0 < deriv Layout.lift (3 / 10 + σ * shift t) := by
  have hb : |σ * shift t| ≤ |shift t| := by
    rw [abs_mul, abs_of_nonneg hσ.1]; exact mul_le_of_le_one_left (abs_nonneg _) hσ.2
  obtain ⟨b1, b2⟩ := abs_lt.1 (hb.trans_lt (abs_shift_lt t))
  obtain ⟨d, hd, hdl⟩ := deriv_lift_pos (h := 3 / 10 + σ * shift t) ⟨by linarith, by linarith⟩
  exact hdl.deriv.symm ▸ hd

/-- The circles are in the box, over the circle of its middle slice. -/
lemma exists_turningCircle_eq {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    ∃ a : ℝ, turningCircle mid w σ t = boxMap mid w !₂[a, cos (2 * π * t), sin (2 * π * t)] := by
  set v := 40 / 3 * (σ * shift t) with hv
  have hb : |σ * shift t| < 3 / 40 := by
    rw [abs_mul, abs_of_nonneg hσ.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) hσ.2) (abs_shift_lt t)
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  have hv1 : 0 < 1 - v ^ 2 := by rw [hv]; nlinarith
  refine ⟨v / √(1 - v ^ 2), ?_⟩
  have hrise : boxRise (v / √(1 - v ^ 2)) = σ * shift t := by
    have hp := Real.sqrt_pos.2 hv1
    have e : 1 + (v / √(1 - v ^ 2)) ^ 2 = (1 / √(1 - v ^ 2)) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt hv1.le]
      field_simp
      ring
    rw [boxRise, e, Real.sqrt_sq (by positivity)]
    field_simp
    linarith [hv]
  simp [turningCircle, boxMap, hrise]

lemma periodic_shift : Periodic shift 1 := fun t => by simp [shift, mul_add]

lemma periodic_turningCircle (σ : ℝ) : Periodic (turningCircle mid w σ) 1 := fun t => by
  simp [turningCircle, periodic_shift t, mul_add]

variable {mid w}

lemma eq_int_of_turningCircle (hw : 0 < w) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {t t' : ℝ}
    (h : turningCircle mid w σ t = turningCircle mid w σ t') : ∃ k : ℤ, t' = t + k := by
  obtain ⟨a, ha⟩ := exists_turningCircle_eq mid w hσ t
  obtain ⟨a', ha'⟩ := exists_turningCircle_eq mid w hσ t'
  have e := injective_boxMap hw (ha ▸ ha' ▸ h)
  have hc : cos (2 * π * t') = cos (2 * π * t) := by
    simpa using congrArg (fun q : Space => q 1) e.symm
  have hs : sin (2 * π * t') = sin (2 * π * t) := by
    simpa using congrArg (fun q : Space => q 2) e.symm
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hc hs)
  exact ⟨k, mul_left_cancel₀ two_pi_pos.ne' (by linear_combination hk)⟩

variable (mid w)

/-- The rate of change of the shift. -/
def shiftSlope (t : ℝ) : ℝ :=
  2 * π * ((-4 * sin (2 * π * t) - 3 * cos (2 * π * t)) / 250 -
    riseSlope (sin (2 * π * t)) * cos (2 * π * t))

lemma hasDerivAt_shift (t : ℝ) : HasDerivAt shift (shiftSlope t) t := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  exact ((((h.cos).const_mul 4).sub ((h.sin).const_mul 3)).div_const 250 |>.sub
    ((hasDerivAt_boxRise _).comp t h.sin)).congr_deriv (by simp [shiftSlope]; ring)

/-- The velocity of a circle of the family. -/
lemma hasDerivAt_turningCircle (σ t : ℝ) :
    HasDerivAt (turningCircle mid w σ)
      !₂[-(2 * π * (3 / 2 * w * spanSlope (cos (2 * π * t)))) * sin (2 * π * t),
        σ * shiftSlope t + 2 * π * riseSlope (sin (2 * π * t)) * cos (2 * π * t),
        deriv Layout.lift (3 / 10 + σ * shift t) * (σ * shiftSlope t)] t := by
  have h : HasDerivAt (fun t : ℝ => 2 * π * t) (2 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * π)
  have hh : HasDerivAt (fun t => 3 / 10 + σ * shift t) (σ * shiftSlope t) t :=
    ((hasDerivAt_shift t).const_mul σ).const_add _
  exact Skein.Encircled.hasDerivAt_coords
    ((((hasDerivAt_boxSpan _).comp t h.cos).const_mul (3 / 2 * w)).const_add mid |>.congr_deriv
      (by ring))
    ((hh.add ((hasDerivAt_boxRise _).comp t h.sin)).congr_deriv (by ring))
    ((((Layout.contDiff_lift.differentiable (by simp)) _).hasDerivAt).comp t hh)

/-! ### Framings -/

/-- The field that leaves the circle in the middle slice. -/
def outField (t : ℝ) : Space := !₂[cos (2 * π * t), sin (2 * π * t), 0]

lemma contDiff_outField : ContDiff ℝ ∞ outField := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [outField] <;> fun_prop

lemma periodic_outField : Periodic outField 1 := fun t => by simp [outField, mul_add]

/-- A positively stretched planar outward vector is not along a velocity of the circles. -/
lemma ne_smul_of_pos {c s A B p q k : ℝ} (hcs : s ^ 2 + c ^ 2 = 1) (hA : 0 < A) (hB : 0 < B)
    (hp : 0 < p) (hq : 0 < q) (h0 : p * c = k * (-A * s)) (h1 : q * s = k * (B * c)) : False := by
  have h : c ^ 2 * (p * q + k ^ 2 * (A * B)) = 0 := by
    linear_combination q * c * h0 - k * A * c * h1
  have hc : c = 0 := by
    refine eq_zero_of_pow_eq_zero ((mul_eq_zero.1 h).resolve_right ?_)
    positivity
  subst hc
  have : q * s = 0 := by linear_combination h1
  have hs : s = 0 := (mul_eq_zero.1 this).resolve_left hq.ne'
  subst hs
  norm_num at hcs

variable {mid w}

/-- The outward field frames every circle of the family. -/
lemma isFraming_outField (hw : 0 < w) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) :
    IsFraming (turningCircle mid w σ) outField := by
  refine ⟨contDiff_outField, periodic_outField, fun t k h => ?_⟩
  rw [(hasDerivAt_turningCircle mid w σ t).deriv] at h
  have h0 := congrArg (fun q : Space => q 0) h
  have h1 := congrArg (fun q : Space => q 1) h
  have h2 := congrArg (fun q : Space => q 2) h
  simp [outField] at h0 h1 h2
  have hcs := sin_sq_add_cos_sq (2 * π * t)
  have hA : 0 < 2 * π * (3 / 2 * w * spanSlope (cos (2 * π * t))) := by
    have := spanSlope_pos (cos (2 * π * t)); positivity
  have hB : 0 < 2 * π * riseSlope (sin (2 * π * t)) := by
    have := riseSlope_pos (sin (2 * π * t)); positivity
  by_cases hk : k = 0
  · rw [hk] at h0 h1
    simp at h0 h1
    rw [h0, h1] at hcs
    norm_num at hcs
  · have hd := deriv_lift_shift_pos hσ t
    have hT : σ * shiftSlope t = 0 := by
      rcases h2 with h2 | h2 | h2 | h2
      · exact absurd h2 hk
      · exact absurd h2 hd.ne'
      · simp [h2]
      · simp [h2]
    exact ne_smul_of_pos hcs hA hB one_pos one_pos (k := k) (by linear_combination h0)
      (by linear_combination h1 + k * hT)

/-- The circles of the family are regular. -/
lemma deriv_turningCircle_ne_zero (hw : 0 < w) {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    deriv (turningCircle mid w σ) t ≠ 0 := fun h => by
  rw [(hasDerivAt_turningCircle mid w σ t).deriv] at h
  have h0 := congrArg (fun q : Space => q 0) h
  have h1 := congrArg (fun q : Space => q 1) h
  have h2 := congrArg (fun q : Space => q 2) h
  simp [(deriv_lift_shift_pos hσ t).ne', pi_ne_zero, hw.ne',
    (spanSlope_pos (cos (2 * π * t))).ne'] at h0 h2
  have hT : σ * shiftSlope t = 0 := by rcases h2 with e | e <;> simp [e]
  simp [hT, h0, pi_ne_zero, (riseSlope_pos (0 : ℝ)).ne'] at h1
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [h0, h1] at this
  norm_num at this

/-- The velocity of the leaning circle. -/
def tiltVelocity (mid w t : ℝ) : Space := deriv (tiltedCircle mid w) t

lemma tiltVelocity_eq (t : ℝ) : tiltVelocity mid w t =
    !₂[-(2 * π * (3 / 2 * w * spanSlope (cos (2 * π * t)))) * sin (2 * π * t),
      2 * π * ((-4 * sin (2 * π * t) - 3 * cos (2 * π * t)) / 250),
      deriv Layout.lift (3 / 10 + shift t) * shiftSlope t] := by
  refine ((hasDerivAt_turningCircle mid w 1 t).deriv.trans ?_)
  ext i
  fin_cases i <;> simp [shiftSlope]
  ring

lemma velocity_planar_ne_zero (hw : 0 < w) (t : ℝ) :
    tiltVelocity mid w t 0 ≠ 0 ∨ tiltVelocity mid w t 1 ≠ 0 := by
  have := spanSlope_pos (cos (2 * π * t))
  have hA : 2 * π * (3 / 2 * w * spanSlope (cos (2 * π * t))) ≠ 0 := by positivity
  by_contra! h
  simp [tiltVelocity_eq] at h
  have h3 := pi_ne_zero
  have hs : sin (2 * π * t) = 0 := by
    rcases h.1 with e | e
    · simp [hw.ne', this.ne'] at e
    · exact e
  have e := h.2
  have := sin_sq_add_cos_sq (2 * π * t)
  rw [hs] at this e
  nlinarith

variable (mid w)

/-- The height by which the left field is bent on its way from the outward one. -/
def bend (t : ℝ) : ℝ :=
  sin (2 * π * t) * deriv Layout.lift (3 / 10 + shift t) *
    (2 * π * (3 / 2 * w * spanSlope (cos (2 * π * t))) + 2 * π * riseSlope (sin (2 * π * t)))

/-- The fields between the outward field and the left one: `a` in the plane, `b` of the bend. -/
def bentField (a b t : ℝ) : Space :=
  (1 - a) • outField t + a • leftField (tiltVelocity mid w t) -
    (a * (1 - b) * bend w t) • EuclideanSpace.single 2 1

lemma contDiff_tiltVelocity : ContDiff ℝ ∞ (tiltVelocity mid w) :=
  (contDiff_infty_iff_deriv.1 (contDiff_turningCircle_curve mid w 1)).2

lemma periodic_tiltVelocity : Periodic (tiltVelocity mid w) 1 := fun t => by
  simp [tiltVelocity_eq, shiftSlope, periodic_shift t, mul_add]

lemma contDiff_bentField : ContDiff ℝ ∞ fun p : (ℝ × ℝ) × ℝ => bentField mid w p.1.1 p.1.2 p.2 := by
  have hl : ContDiff ℝ ∞ (deriv Layout.lift) := (contDiff_infty_iff_deriv.1 Layout.contDiff_lift).2
  have hb : ContDiff ℝ ∞ (bend w) := by
    have h : ∀ c : ℝ, 0 < c → ContDiff ℝ ∞ fun x : ℝ => 1 / (√(c + x ^ 2) * (c + x ^ 2)) :=
      fun c hc => contDiff_const.div
        (((contDiff_const.add (contDiff_id.pow 2)).sqrt fun x => by positivity).mul
          (contDiff_const.add (contDiff_id.pow 2))) fun x => by positivity
    have h1 : ContDiff ℝ ∞ spanSlope := by
      have e : spanSlope = fun x => 5 / 16 * (1 / (√(5 / 16 + x ^ 2) * (5 / 16 + x ^ 2))) :=
        funext fun x => by simp [spanSlope, div_eq_mul_inv]
      exact e ▸ contDiff_const.mul (h _ (by norm_num))
    have h2 : ContDiff ℝ ∞ riseSlope := contDiff_const.mul (h 1 one_pos)
    have hsin : ContDiff ℝ ∞ fun t : ℝ => sin (2 * π * t) := by fun_prop
    exact (hsin.mul (hl.comp (contDiff_const.add contDiff_shift))).mul
      ((contDiff_const.mul (contDiff_const.mul (h1.comp (by fun_prop)))).add
        (contDiff_const.mul (h2.comp hsin)))
  have hL : ContDiff ℝ ∞ fun t => leftField (tiltVelocity mid w t) := by
    have hv := contDiff_euclidean.1 (contDiff_tiltVelocity mid w)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · exact (hv 1).neg
    · exact hv 0
    · exact contDiff_const
  exact (((contDiff_const.sub contDiff_fst.fst).smul (contDiff_outField.comp contDiff_snd)).add
    (contDiff_fst.fst.smul (hL.comp contDiff_snd))).sub
    (((contDiff_fst.fst.mul (contDiff_const.sub contDiff_fst.snd)).mul
      (hb.comp contDiff_snd)).smul contDiff_const)

variable {mid w}

/-- No combination of the outward vector and the left one, bent so far, is along the velocity. -/
lemma bend_algebra {c s A B H d a b k : ℝ} (hA : 0 < A) (hB : 0 < B) (hd : 0 < d)
    (ha : a ∈ Icc (0 : ℝ) 1) (hab : a = 1 ∨ b = 0) (hH : H ≠ 0 ∨ s ≠ 0)
    (hD : s = 0 → H * c < 0) (h0 : (1 - a) * c - a * H = k * (-A * s))
    (h1 : (1 - a) * s + a * (-A * s) = k * H)
    (h2 : -(a * (1 - b) * (s * d * (A + B))) = k * (d * (H - B * c))) : False := by
  have hdet : (1 - a) * (-A * s ^ 2 - H * c) + a * (A ^ 2 * s ^ 2 + H ^ 2) = 0 := by
    linear_combination (-A * s) * h1 - H * h0
  have hdot : k * (A ^ 2 * s ^ 2 + H ^ 2) = (1 - a) * (s * (H - A * c)) := by
    linear_combination -(-A * s) * h0 - H * h1
  have hV : 0 < A ^ 2 * s ^ 2 + H ^ 2 := by rcases hH with h | h <;> positivity
  have ha1 : a ≠ 1 := fun e => by
    subst e
    simp at hdet
    linarith
  obtain rfl := hab.resolve_left ha1
  have hkey : (1 - a) * (s * (d * (H ^ 2 + (A + B) * A * s ^ 2 + A * B * c ^ 2))) = 0 := by
    linear_combination -(d * (H - B * c)) * hdot - (A ^ 2 * s ^ 2 + H ^ 2) * h2 -
      (s * d * (A + B)) * hdet
  rcases eq_or_ne s 0 with rfl | hs
  · have hHc : 0 < -(H * c) := neg_pos.2 (hD rfl)
    have h1a : 0 < 1 - a := sub_pos.2 (lt_of_le_of_ne ha.2 ha1)
    nlinarith [mul_nonneg ha.1 (sq_nonneg H), mul_pos h1a hHc]
  · refine (ne_of_gt ?_) ((mul_eq_zero.1 ((mul_eq_zero.1 hkey).resolve_left
      (sub_ne_zero.2 ha1.symm))).resolve_left hs)
    have : 0 < (A + B) * A * s ^ 2 := by positivity
    have : 0 ≤ A * B * c ^ 2 := by positivity
    exact mul_pos hd (by nlinarith)

/-- The bent fields frame the leaning circle. -/
lemma isFraming_bentField (hw : 0 < w) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hab : a = 1 ∨ b = 0) :
    IsFraming (tiltedCircle mid w) (bentField mid w a b) := by
  have hp : ContDiff ℝ ∞ fun t : ℝ => ((a, b), t) := contDiff_const.prodMk contDiff_id
  have hs : ContDiff ℝ ∞ (bentField mid w a b) := by
    simpa only [Function.comp_def] using! (contDiff_bentField mid w).comp hp
  refine ⟨hs, fun t => ?_, fun t k h => ?_⟩
  · have h : bend w (t + 1) = bend w t := by simp [bend, periodic_shift t, mul_add]
    simp only [bentField, periodic_outField t, periodic_tiltVelocity mid w t, h]
  change _ = k • tiltVelocity mid w t at h
  rw [bentField, tiltVelocity_eq] at h
  have h0 := congrArg (fun q : Space => q 0) h
  have h1 := congrArg (fun q : Space => q 1) h
  have h2 := congrArg (fun q : Space => q 2) h
  simp only [outField, leftField, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, mul_zero, sub_zero,
    mul_one] at h0 h1 h2
  have hS := spanSlope_pos (cos (2 * π * t))
  have hR := riseSlope_pos (sin (2 * π * t))
  have hpy := sin_sq_add_cos_sq (2 * π * t)
  refine bend_algebra (A := 2 * π * (3 / 2 * w * spanSlope (cos (2 * π * t))))
    (B := 2 * π * riseSlope (sin (2 * π * t)))
    (H := 2 * π * ((-4 * sin (2 * π * t) - 3 * cos (2 * π * t)) / 250))
    (c := cos (2 * π * t)) (s := sin (2 * π * t))
    (d := deriv Layout.lift (3 / 10 + shift t)) (k := k) (by positivity) (by positivity)
    (by simpa using deriv_lift_shift_pos (σ := 1) ⟨zero_le_one, le_rfl⟩ t) ha hab ?_ ?_ ?_ ?_ ?_
  · rcases eq_or_ne (sin (2 * π * t)) 0 with e | e
    · refine .inl fun hH => ?_
      rw [e] at hH hpy
      simp [pi_ne_zero] at hH
      rw [hH] at hpy
      norm_num at hpy
    · exact .inr e
  · intro e
    rw [e] at hpy ⊢
    nlinarith [pi_pos]
  · linear_combination h0
  · linear_combination h1
  · have e : shiftSlope t = 2 * π * ((-4 * sin (2 * π * t) - 3 * cos (2 * π * t)) / 250) -
        2 * π * riseSlope (sin (2 * π * t)) * cos (2 * π * t) := by rw [shiftSlope]; ring
    rw [e, bend] at h2
    linear_combination h2

/-- The outward framing of the leaning circle is the left one. -/
lemma areFramingsHomotopic_leftField (hw : 0 < w) :
    AreFramingsHomotopic (tiltedCircle mid w) outField
      fun t => leftField (tiltVelocity mid w t) := by
  have hσ : ContDiff ℝ ∞ smoothTransition := smoothTransition.contDiff
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      ((smoothTransition (2 * p.1), smoothTransition (2 * p.1 - 1)), p.2) :=
    ((hσ.comp (contDiff_const.mul contDiff_fst)).prodMk
      (hσ.comp ((contDiff_const.mul contDiff_fst).sub contDiff_const))).prodMk contDiff_snd
  have hF : ContDiff ℝ ∞ (uncurry fun u t : ℝ =>
      bentField mid w (smoothTransition (2 * u)) (smoothTransition (2 * u - 1)) t) := by
    simpa only [Function.comp_def, Function.uncurry_def] using! (contDiff_bentField mid w).comp hp
  refine ⟨fun u t => bentField mid w (smoothTransition (2 * u)) (smoothTransition (2 * u - 1)) t,
    hF,
    fun u => isFraming_bentField hw ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩ ?_,
    ?_, ?_⟩
  · rcases le_total (2 * u) 1 with h | h
    · exact .inr (smoothTransition.zero_of_nonpos (by linarith))
    · exact .inl (smoothTransition.one_of_one_le h)
  · funext t
    simp [bentField, smoothTransition.zero_of_nonpos]
  · funext t
    simp [bentField, smoothTransition.one_of_one_le, show (2 : ℝ) - 1 = 1 by norm_num]

/-- The framing of the circle of the box is the outward one. -/
lemma areFramingsHomotopic_tubeVector (hw : 0 < w) :
    AreFramingsHomotopic ((boxKnot (boxMap_chart (mid := mid) hw).1 (injective_boxMap hw)).curve
        (0 : Fin 1))
      ((boxKnot (boxMap_chart (mid := mid) hw).1 (injective_boxMap hw)).framing (0 : Fin 1))
      outField := by
  set K := boxKnot (boxMap_chart (mid := mid) hw).1 (injective_boxMap hw)
  have hsys := SphereHandle.isTubeSystem_boxTube (boxMap_chart (mid := mid) hw).1
    (injective_boxMap hw)
  have hsq : ∀ e : ℝ, squeeze (1 / 2) (e : ℂ) = ((1 / 2 * (e / √(1 + e ^ 2)) : ℝ) : ℂ) :=
      fun e => by
    rw [squeeze_eq (by norm_num), Complex.norm_real, Real.norm_eq_abs, sq_abs,
      Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    ring
  have htube : ∀ t e : ℝ, boxTube (boxMap mid w) (0 : Fin 1) (t, (e : ℂ)) =
      !₂[mid + 3 / 2 * w * boxSpan ((1 + 1 / 2 * (e / √(1 + e ^ 2))) * cos (2 * π * t)),
        3 / 10 + boxRise ((1 + 1 / 2 * (e / √(1 + e ^ 2))) * sin (2 * π * t)),
        Layout.lift (3 / 10)] := fun t e => by
    rw [boxTube, SliceBox.tube, hsq]
    simp [SliceBox.cylinder, boxMap, boxRise]
  have hcurve : K.curve (0 : Fin 1) = turningCircle mid w 0 := funext fun t => by
    show boxTube (boxMap mid w) (0 : Fin 1) (t, 0) = _
    rw [← Complex.ofReal_zero, htube]
    simp [turningCircle]
  have hfr : ∀ t, K.framing (0 : Fin 1) t =
      !₂[3 / 4 * w * spanSlope (cos (2 * π * t)) * cos (2 * π * t),
        1 / 2 * riseSlope (sin (2 * π * t)) * sin (2 * π * t), 0] := fun t => by
    have h1 := ((hsys.contDiff (0 : Fin 1)).differentiable (by simp)
      (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) t).prodMk (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))))
        (by simp)
    have hρ : HasDerivAt (fun e : ℝ => 1 + 1 / 2 * (e / √(1 + e ^ 2))) (1 / 2) 0 :=
      (((ratio_facts one_pos 0).2.const_mul (1 / 2)).const_add 1).congr_deriv (by simp)
    have hc := hρ.mul_const (cos (2 * π * t))
    have hs := hρ.mul_const (sin (2 * π * t))
    have h2 : HasDerivAt (fun e : ℝ => boxTube (boxMap mid w) (0 : Fin 1) (t, (e : ℂ)))
        !₂[3 / 4 * w * spanSlope (cos (2 * π * t)) * cos (2 * π * t),
          1 / 2 * riseSlope (sin (2 * π * t)) * sin (2 * π * t), 0] 0 := by
      simp only [htube]
      exact Skein.Encircled.hasDerivAt_coords
        ((((hasDerivAt_boxSpan (cos (2 * π * t))).comp_of_eq 0 hc (by simp)).const_mul
            (3 / 2 * w)).const_add mid |>.congr_deriv (by ring))
        ((((hasDerivAt_boxRise (sin (2 * π * t))).comp_of_eq 0 hs (by simp))).const_add (3 / 10)
          |>.congr_deriv (by ring))
        (hasDerivAt_const 0 _)
    show fderiv ℝ (boxTube (boxMap mid w) (0 : Fin 1)) (t, 0) (0, 1) = _
    have h3 := h1.unique h2
    simpa using h3
  have hfK := K.isFraming (0 : Fin 1)
  rw [hcurve] at hfK ⊢
  set v : ℝ → Space := K.framing (0 : Fin 1) with hv
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℝ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  refine ⟨fun u t => (1 - smoothTransition u) • v t +
      smoothTransition u • outField t,
    ((contDiff_const.sub hσ).smul (hfK.smooth.comp contDiff_snd)).add
      (hσ.smul (contDiff_outField.comp contDiff_snd)),
    fun u => ⟨(hfK.smooth.const_smul _).add (contDiff_outField.const_smul _),
      fun t => by simp only [hfK.periodic t, periodic_outField t], fun t k h => ?_⟩,
    by funext t; simp [hv], by funext t; simp⟩
  rw [(hasDerivAt_turningCircle mid w 0 t).deriv] at h
  simp only [hfr] at h
  have h0 := congrArg (fun q : Space => q 0) h
  have h1 := congrArg (fun q : Space => q 1) h
  simp [outField] at h0 h1
  set σ := smoothTransition u
  have hσ0 : 0 ≤ σ := smoothTransition.nonneg _
  have hσ1 : σ ≤ 1 := smoothTransition.le_one _
  have hS := spanSlope_pos (cos (2 * π * t))
  have hR := riseSlope_pos (sin (2 * π * t))
  have hmix : ∀ P : ℝ, 0 < P → 0 < (1 - σ) * P + σ := fun P hP => by
    rcases hσ1.lt_or_eq with e | e
    · have := mul_pos (sub_pos.2 e) hP; linarith
    · simp [e]
  exact ne_smul_of_pos (sin_sq_add_cos_sq (2 * π * t))
    (A := 2 * π * (3 / 2 * w * spanSlope (cos (2 * π * t))))
    (B := 2 * π * riseSlope (sin (2 * π * t))) (by positivity) (by positivity)
    (hmix (3 / 4 * w * spanSlope (cos (2 * π * t))) (by positivity))
    (hmix (1 / 2 * riseSlope (sin (2 * π * t))) (by positivity)) (k := k)
    (by linear_combination h0) (by linear_combination h1)

/-- The leaning circle with the framing to the left of it. -/
def tiltedLink (hw : 0 < w) : SpatialFramedLink where
  numComponents := 1
  curve _ := tiltedCircle mid w
  smooth _ := contDiff_turningCircle_curve mid w 1
  periodic _ := periodic_turningCircle mid w 1
  deriv_ne_zero _ t := deriv_turningCircle_ne_zero hw ⟨zero_le_one, le_rfl⟩ t
  eq_imp i j s t h := ⟨Subsingleton.elim _ _,
    eq_int_of_turningCircle hw ⟨zero_le_one, le_rfl⟩ h⟩
  framing _ t := leftField (tiltVelocity mid w t)
  isFraming _ := by
    have h := isFraming_bentField (mid := mid) hw (a := 1) (b := 1) ⟨zero_le_one, le_rfl⟩ (.inl rfl)
    have e : bentField mid w 1 1 = fun t => leftField (tiltVelocity mid w t) :=
      funext fun t => by simp [bentField]
    exact e ▸ h

/-! ### Off the graph -/

variable {l : Layout}

/-- The last points are near the middle of the box and the others left of it. -/
def IsBundleBox (l : Layout) (n : ℕ) (mid w : ℝ) : Prop :=
  ∀ j : Fin l.points, (j.1 < n → l.pointTrack j ≤ mid - 3 / 2 * w) ∧
    (n ≤ j.1 → |l.pointTrack j - mid| ≤ w)

/-- The circles of the family miss the graph. -/
lemma turningCircle_notMem {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
    (C : Colouring l κ) (B : Boxes C Coupon) {n : ℕ} (hw : 0 < w) (hbox : IsBundleBox l n mid w)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (t : ℝ) :
    turningCircle mid w σ t ∉ (graph C B).1.image := by
  obtain ⟨a, ha⟩ := exists_turningCircle_eq mid w hσ t
  rw [ha]
  intro h
  obtain ⟨j, hs, hj⟩ := (boxMap_mem_graph_iff C B hw _).1 h
  simp only [Matrix.cons_val] at hs hj
  have hb : ∀ c : ℝ, c ^ 2 = 1 → boxSpan c ∈ Ioo (-1 : ℝ) 1 ∧ 2 / 3 < |boxSpan c| := fun c hc => by
    refine ⟨boxSpan_mem c, ?_⟩
    rw [boxSpan, hc, abs_div, abs_of_pos (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 5 / 16 + 1)),
      lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num)), show |c| = 1 by
        rw [← Real.sqrt_sq_eq_abs, hc, Real.sqrt_one]]
    have : √(5 / 16 + 1 : ℝ) < 3 / 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb _ (by
    have := sin_sq_add_cos_sq (2 * π * t); rw [hs] at this; linarith)
  rcases lt_or_ge j.1 n with e | e
  · have := (hbox j).1 e
    nlinarith
  · have := (hbox j).2 e
    rw [hj, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : 0 < 3 / 2 * w)] at this
    nlinarith

variable {r : ℕ} [r.AtLeastTwo]
  {C : Colouring l (UnrolledWeightModule r)}
  (B : Boxes C (CouponColour (UnrolledWeightModule r)))

/-- The graph with the circle of the box is isotopic to the graph with the leaning circle, framed
to the left of it. -/
theorem exists_tiltedLink_isIsotopic {n : ℕ} (hw : 0 < w) (hbox : IsBundleBox l n mid w)
    (hd : Disjoint (boxKnot (boxMap_chart (mid := mid) hw).1
      (injective_boxMap hw)).toFramedLink.image (graph C B).1.image)
    (u : Fin 1 → UnrolledWeightModule r) :
    ∃ hd' : Disjoint (tiltedLink (mid := mid) hw).toFramedLink.image (graph C B).1.image,
      (SpaceRibbonGraph.withLoops (graph C B)
          (boxKnot (boxMap_chart (mid := mid) hw).1 (injective_boxMap hw)).toFramedLink u
          hd).IsIsotopic
        (SpaceRibbonGraph.withLoops (graph C B) (tiltedLink (mid := mid) hw).toFramedLink u
          hd') := by
  set K := boxKnot (boxMap_chart (mid := mid) hw).1 (injective_boxMap hw)
  have h0 := areFramingsHomotopic_tubeVector (mid := mid) hw
  have hcurve : ∀ i, K.curve i = turningCircle mid w 0 := fun i => funext fun t => by
    show boxMap mid w (SliceBox.tube (t, 0)) = _
    simp [SliceBox.tube, SliceBox.cylinder, squeeze_zero, turningCircle, boxMap, boxRise]
  have hout : ∀ σ : ℝ, σ ∈ Icc (0 : ℝ) 1 →
      IsFraming (turningCircle mid w σ) outField := fun σ hσ => isFraming_outField hw hσ
  let K' : SpatialFramedLink := ⟨K.toLink, fun _ => outField, fun i => by
    show IsFraming (K.curve i) _
    rw [hcurve]; exact hout 0 ⟨le_rfl, zero_le_one⟩⟩
  let T : SpatialFramedLink := ⟨(tiltedLink (mid := mid) hw).toLink, fun _ => outField,
    fun _ => hout 1 ⟨zero_le_one, le_rfl⟩⟩
  have hmem : ∀ (F : SpatialFramedLink) (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 →
      (∀ i, F.curve i = turningCircle mid w σ) →
      Disjoint F.toFramedLink.image (graph C B).1.image := fun F σ hσ hF => by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    show F.curve i t ∉ _
    rw [hF i]
    exact turningCircle_notMem C B hw hbox hσ t
  have hdK' := hmem K' 0 ⟨le_rfl, zero_le_one⟩ hcurve
  have hdT := hmem T 1 ⟨zero_le_one, le_rfl⟩ fun _ => rfl
  have hdL := hmem (tiltedLink (mid := mid) hw) 1 ⟨zero_le_one, le_rfl⟩ fun _ => rfl
  refine ⟨hdL, ?_⟩
  have h1 := SpaceRibbonGraph.withLoops_isIsotopic_of_framings (graph C B) K (fun _ => outField)
    K'.isFraming (fun i => by
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) i 0
      exact h0) u hd hdK'
  have h3 := SpaceRibbonGraph.withLoops_isIsotopic_of_framings (graph C B) T
    (fun i => (tiltedLink (mid := mid) hw).framing i) (tiltedLink (mid := mid) hw).isFraming
    (fun _ => areFramingsHomotopic_leftField hw) u hdT hdL
  have hσ : ∀ s, smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨smoothTransition.nonneg s, smoothTransition.le_one s⟩
  have h2 := SpaceRibbonGraph.withLoops_isIsotopic_of_family (graph C B) (L := K'.toFramedLink)
    (L' := T.toFramedLink)
    (fun _ p => framedPoint (turningCircle mid w (smoothTransition p.1) p.2) (outField p.2))
    (Equiv.refl _) (fun _ => Skein.RibbonExamples.contMDiff_framedPoint
      ((contDiff_turningCircle mid w).comp
        ((smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
      (contDiff_outField.comp contDiff_snd))
    (fun s => ((⟨⟨1, fun _ => turningCircle mid w (smoothTransition s),
      fun _ => contDiff_turningCircle_curve mid w _,
      fun _ => periodic_turningCircle mid w _,
      fun _ t => deriv_turningCircle_ne_zero hw (hσ s) t,
      fun _ _ _ _ h => ⟨Subsingleton.elim _ _, eq_int_of_turningCircle hw (hσ s) h⟩⟩,
      fun _ => outField, fun _ => hout _ (hσ s)⟩ :
        SpatialFramedLink).toFramedLink).isFramedLinkBand)
    (fun i t => by
      show framedPoint (turningCircle mid w (smoothTransition 0) t) (outField t) = _
      rw [smoothTransition.zero]
      exact congrArg (framedPoint · (outField t)) (congrFun (hcurve i) t).symm)
    (fun i t => by
      show _ = framedPoint (turningCircle mid w 1 t) _
      rw [smoothTransition.one])
    (fun s i t => turningCircle_notMem C B hw hbox (hσ s) t) u hdK' hdT
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)

end Canon.JohnsonModel

end
