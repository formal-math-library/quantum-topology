/-
Charts of the two pairs of pants into which the standard fusion curve cuts the four-holed sphere.
-/
import Canon.Lemmas.Surface.HalfTwistModel

/-!
# Charts for the standard fusion

The circle `|z + 1| = 2` cuts the disc of radius `4` with holes about `-2`, `0`, `2` into the
translate by `-1` of the standard pair of pants and an outer piece.  A scaling, two turns and two
radial stretchings give a homeomorphism of the plane that carries the standard pair of pants
onto the outer piece, affine on each hole and outside, lowest points to lowest points.
-/

open Metric Set

noncomputable section

namespace Surface.FusionWitness

open Planar (profile turn turnHomeo pantsHoles)

/-- The factor of the radial stretching which takes radius `r₀` to `r₁` and fixes radii from `s`. -/
def stretchFactor (r₀ r₁ s x : ℝ) : ℝ :=
  1 + (r₁ - r₀) * (profile r₀ s x / max x r₀)

/-- The radial stretching about `a` which takes radius `r₀` to `r₁` and fixes radii from `s`. -/
def stretch (a : ℂ) (r₀ r₁ s : ℝ) (z : ℂ) : ℂ :=
  a + (stretchFactor r₀ r₁ s ‖z - a‖ : ℂ) * (z - a)

theorem stretchFactor_of_le {r₀ r₁ s x : ℝ} (h0 : 0 < r₀) (hs : r₀ < s) (hx : x ≤ r₀) :
    stretchFactor r₀ r₁ s x = r₁ / r₀ := by
  rw [stretchFactor, Planar.profile_eq_one hs hx, max_eq_right hx]
  field_simp
  ring

theorem stretchFactor_of_ge {r₀ r₁ s x : ℝ} (hs : r₀ < s) (hx : s ≤ x) :
    stretchFactor r₀ r₁ s x = 1 := by
  rw [stretchFactor, Planar.profile_eq_zero hs hx]
  simp

/-- Between the two radii the radius changes affinely. -/
theorem stretchFactor_mul_of_mem {r₀ r₁ s x : ℝ} (h0 : 0 < r₀) (hs : r₀ < s) (hx : r₀ ≤ x)
    (hx' : x ≤ s) :
    stretchFactor r₀ r₁ s x * x = r₁ + (x - r₀) * (s - r₁) / (s - r₀) := by
  have hd : s - r₀ ≠ 0 := (sub_pos.2 hs).ne'
  have hp : profile r₀ s x = (s - x) / (s - r₀) := by
    rw [profile, min_eq_right ((div_le_one (sub_pos.2 hs)).2 (by linarith)),
      max_eq_right (div_nonneg (sub_nonneg.2 hx') (sub_pos.2 hs).le)]
  have hxne : x ≠ 0 := (h0.trans_le hx).ne'
  rw [stretchFactor, hp, max_eq_left hx]
  field_simp
  ring

theorem stretchFactor_pos {r₀ r₁ s : ℝ} (h0 : 0 < r₀) (h1 : 0 < r₁) (hs : r₀ < s) (hs' : r₁ < s)
    (x : ℝ) : 0 < stretchFactor r₀ r₁ s x := by
  rcases le_total x r₀ with h | h
  · rw [stretchFactor_of_le h0 hs h]
    positivity
  rcases le_total x s with h' | h'
  · refine pos_of_mul_pos_left ?_ (h0.trans_le h).le
    rw [stretchFactor_mul_of_mem h0 hs h h']
    have := div_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hs'.le)) (sub_nonneg.2 hs.le)
    linarith
  · rw [stretchFactor_of_ge hs h']
    exact one_pos

theorem continuous_stretchFactor {r₀ : ℝ} (h0 : 0 < r₀) (r₁ s : ℝ) :
    Continuous (stretchFactor r₀ r₁ s) := by
  have := Planar.continuous_profile r₀ s
  unfold stretchFactor
  exact continuous_const.add (continuous_const.mul
    (this.div₀ (by fun_prop) fun x => (h0.trans_le (le_max_right _ _)).ne'))

theorem stretch_stretch {a : ℂ} {r₀ r₁ s : ℝ} (h0 : 0 < r₀) (h1 : 0 < r₁) (hs : r₀ < s)
    (hs' : r₁ < s) (z : ℂ) : stretch a r₁ r₀ s (stretch a r₀ r₁ s z) = z := by
  set x := ‖z - a‖ with hx
  have hpos := stretchFactor_pos h0 h1 hs hs' x
  have hd : s - r₀ ≠ 0 := (sub_pos.2 hs).ne'
  have hd' : s - r₁ ≠ 0 := (sub_pos.2 hs').ne'
  have key : stretchFactor r₁ r₀ s (stretchFactor r₀ r₁ s x * x) * stretchFactor r₀ r₁ s x = 1 := by
    rcases le_total x r₀ with h | h
    · rw [stretchFactor_of_le h0 hs h, stretchFactor_of_le h1 hs']
      · field_simp
      · rw [div_mul_eq_mul_div, div_le_iff₀ h0]
        exact mul_le_mul_of_nonneg_left h h1.le
    rcases le_total x s with h' | h'
    · have hy := stretchFactor_mul_of_mem (r₁ := r₁) h0 hs h h'
      have hxpos : 0 < x := h0.trans_le h
      have h2 : r₁ ≤ stretchFactor r₀ r₁ s x * x := by
        rw [hy]
        have := div_nonneg (mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 hs'.le))
          (sub_nonneg.2 hs.le)
        linarith
      have h3 : stretchFactor r₀ r₁ s x * x ≤ s := by
        rw [hy]
        have : (x - r₀) * (s - r₁) / (s - r₀) ≤ s - r₁ := by
          rw [div_le_iff₀ (sub_pos.2 hs)]
          nlinarith
        linarith
      have h4 := stretchFactor_mul_of_mem (r₁ := r₀) h1 hs' h2 h3
      refine mul_right_cancel₀ hxpos.ne' ?_
      rw [one_mul, mul_assoc, h4, hy]
      field_simp
      ring
    · rw [stretchFactor_of_ge hs h', one_mul, stretchFactor_of_ge hs' h', mul_one]
  have hn : ‖(stretchFactor r₀ r₁ s x : ℂ) * (z - a)‖ = stretchFactor r₀ r₁ s x * x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le, hx]
  rw [stretch, stretch, add_sub_cancel_left, ← hx, hn, ← mul_assoc, ← Complex.ofReal_mul, key]
  simp

theorem continuous_stretch (a : ℂ) {r₀ : ℝ} (h0 : 0 < r₀) (r₁ s : ℝ) :
    Continuous (stretch a r₀ r₁ s) := by
  have := continuous_stretchFactor h0 r₁ s
  unfold stretch
  fun_prop

/-- A radial stretching as a homeomorphism. -/
def stretchHomeo (a : ℂ) {r₀ r₁ s : ℝ} (h0 : 0 < r₀) (h1 : 0 < r₁) (hs : r₀ < s) (hs' : r₁ < s) :
    ℂ ≃ₜ ℂ where
  toFun := stretch a r₀ r₁ s
  invFun := stretch a r₁ r₀ s
  left_inv := stretch_stretch h0 h1 hs hs'
  right_inv := stretch_stretch h1 h0 hs' hs
  continuous_toFun := continuous_stretch a h0 r₁ s
  continuous_invFun := continuous_stretch a h1 r₀ s

/-- A radial stretching preserves orientation. -/
theorem isOrientationPreservingAt_stretch (a : ℂ) {r₀ r₁ s : ℝ} (h0 : 0 < r₀) (h1 : 0 < r₁)
    (hs : r₀ < s) (hs' : r₁ < s) (x : ℂ) :
    IsOrientationPreservingAt (stretch a r₀ r₁ s) x := by
  refine isOrientationPreservingAt_of_homotopy (continuous_stretch a h0 r₁ s).continuousAt one_pos
    (fun t y => stretch a r₀ ((1 - t) * r₁ + t * r₀) s y -
      stretch a r₀ ((1 - t) * r₁ + t * r₀) s x) ?_ (fun y _ => by simp)
    (fun y _ => by simp [stretch, stretchFactor]) fun t ht y hy => ?_
  · have hp := Planar.continuous_profile r₀ s
    have hq : Continuous fun x : ℝ => profile r₀ s x / max x r₀ :=
      hp.div₀ (by fun_prop) fun x => (h0.trans_le (le_max_right _ _)).ne'
    have hc : ∀ u : ℝ × ℂ → ℂ, Continuous u → Continuous fun p : ℝ × ℂ =>
        stretch a r₀ ((1 - p.1) * r₁ + p.1 * r₀) s (u p) := fun u hu => by
      have hg : Continuous fun p : ℝ × ℂ => profile r₀ s ‖u p - a‖ / max ‖u p - a‖ r₀ :=
        hq.comp (hu.sub continuous_const).norm
      have hb : Continuous fun p : ℝ × ℂ => (1 - p.1) * r₁ + p.1 * r₀ - r₀ := by fun_prop
      exact continuous_const.add ((Complex.continuous_ofReal.comp
        (continuous_const.add (hb.mul hg))).mul (hu.sub continuous_const))
    exact ((hc _ continuous_snd).sub (hc _ continuous_const)).continuousOn
  · have hp : 0 < (1 - t) * r₁ + t * r₀ := by
      rcases ht.1.eq_or_lt with e | e
      · rw [← e]; simpa using h1
      · have : 0 ≤ (1 - t) * r₁ := mul_nonneg (sub_nonneg.2 ht.2) h1.le
        nlinarith
    have hlt : (1 - t) * r₁ + t * r₀ < s := by
      rcases ht.1.eq_or_lt with e | e
      · rw [← e]; simpa using hs'
      · have : (1 - t) * r₁ ≤ (1 - t) * s := mul_le_mul_of_nonneg_left hs'.le (sub_nonneg.2 ht.2)
        nlinarith
    rw [sub_ne_zero]
    exact (stretchHomeo a h0 hp hs hlt).injective.ne hy.2

/-- Doubling as a homeomorphism. -/
def doubleHomeo : ℂ ≃ₜ ℂ :=
  Homeomorph.mulLeft₀ 2 two_ne_zero

/-- Doubling preserves orientation. -/
theorem isOrientationPreservingAt_double (x : ℂ) : IsOrientationPreservingAt doubleHomeo x := by
  refine isOrientationPreservingAt_of_homotopy doubleHomeo.continuous.continuousAt one_pos
    (fun t y => ((2 - t : ℝ) : ℂ) * (y - x)) (by fun_prop)
    (fun y _ => by simp [doubleHomeo]; ring) (fun y _ => by norm_num)
    fun t ht y hy => mul_ne_zero ?_ (sub_ne_zero.2 hy.2)
  exact_mod_cast (by linarith [ht.2] : (0 : ℝ) < 2 - t).ne'

/-- The chart of the outer piece. -/
def outerChart : ℂ ≃ₜ ℂ :=
  (((doubleHomeo.trans (stretchHomeo 2 (r₀ := 1) (r₁ := 1 / 2) (s := 3 / 2) one_pos (by norm_num)
    (by norm_num) (by norm_num))).trans (turnHomeo (-3 / 2) Real.pi (3 / 2) (19 / 10))).trans
      (turnHomeo (-1) (-Real.pi) 1 (6 / 5))).trans
        (stretchHomeo (-1) (r₀ := 1) (r₁ := 2) (s := 12 / 5) one_pos two_pos (by norm_num)
          (by norm_num))

theorem outerChart_apply (z : ℂ) : outerChart z = stretch (-1) 1 2 (12 / 5)
    (turn (-1) (-Real.pi) 1 (6 / 5) (turn (-3 / 2) Real.pi (3 / 2) (19 / 10)
      (stretch 2 1 (1 / 2) (3 / 2) (2 * z)))) := rfl

/-- The chart of the outer piece preserves orientation. -/
theorem isOrientationPreservingAt_outerChart (z : ℂ) :
    IsOrientationPreservingAt outerChart z :=
  (isOrientationPreservingAt_stretch _ one_pos two_pos (by norm_num) (by norm_num) _).comp
    ((Planar.isOrientationPreservingAt_turn _ _ _ _ _).comp
      ((Planar.isOrientationPreservingAt_turn _ _ _ _ _).comp
        ((isOrientationPreservingAt_stretch _ one_pos (by norm_num) (by norm_num) (by norm_num)
          _).comp (isOrientationPreservingAt_double z))))

theorem stretch_of_le {a z : ℂ} {r₀ r₁ s : ℝ} (h0 : 0 < r₀) (hs : r₀ < s) (h : ‖z - a‖ ≤ r₀) :
    stretch a r₀ r₁ s z = a + ((r₁ / r₀ : ℝ) : ℂ) * (z - a) := by
  rw [stretch, stretchFactor_of_le h0 hs h]

theorem stretch_of_ge {a z : ℂ} {r₀ r₁ s : ℝ} (hs : r₀ < s) (h : s ≤ ‖z - a‖) :
    stretch a r₀ r₁ s z = z := by
  rw [stretch, stretchFactor_of_ge hs h]
  simp

/-- The left hole is blown up to the disc inside the curve. -/
theorem outerChart_left {z : ℂ} (hz : ‖z + 1‖ ≤ 1 / 2) : outerChart z = 4 * z + 3 := by
  have hw : ‖2 * z + 2‖ ≤ 1 := by
    rw [show 2 * z + 2 = 2 * (z + 1) by ring, norm_mul, Complex.norm_ofNat]
    linarith
  have h1 : stretch 2 1 (1 / 2) (3 / 2) (2 * z) = 2 * z := by
    refine stretch_of_ge (by norm_num) ?_
    have h := norm_sub_norm_le (4 : ℂ) (2 * z + 2)
    rw [Complex.norm_ofNat, show (4 : ℂ) - (2 * z + 2) = -(2 * z - 2) by ring, norm_neg] at h
    linarith
  have h2 : turn (-3 / 2) Real.pi (3 / 2) (19 / 10) (2 * z) = -3 - 2 * z := by
    rw [Planar.turn_of_le (by norm_num) ?_, Complex.exp_pi_mul_I]
    · ring
    · have h := norm_add_le (2 * z + 2) (-(1 / 2) : ℂ)
      rw [norm_neg, show 2 * z + 2 + -(1 / 2) = 2 * z - -3 / 2 by ring] at h
      norm_num at h
      norm_num
      linarith
  have h3 : turn (-1) (-Real.pi) 1 (6 / 5) (-3 - 2 * z) = 2 * z + 1 := by
    rw [Planar.turn_of_le (by norm_num)
      (by rwa [show -3 - 2 * z - -1 = -(2 * z + 2) by ring, norm_neg])]
    push_cast
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    ring
  rw [outerChart_apply, h1, h2, h3, stretch_of_le one_pos (by norm_num)
    (by rwa [show 2 * z + 1 - -1 = 2 * z + 2 by ring])]
  push_cast
  ring

/-- The right hole is translated. -/
theorem outerChart_right {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) : outerChart z = z + 1 := by
  have hw : ‖2 * z - 2‖ ≤ 1 := by
    rw [show 2 * z - 2 = 2 * (z - 1) by ring, norm_mul, Complex.norm_ofNat]
    linarith
  have h1 : stretch 2 1 (1 / 2) (3 / 2) (2 * z) = z + 1 := by
    rw [stretch_of_le one_pos (by norm_num) hw]
    push_cast
    ring
  have key : ∀ (a : ℂ) (m : ℝ), m + 1 / 2 ≤ ‖(2 : ℂ) - a‖ → m ≤ ‖z + 1 - a‖ := fun a m hm => by
    have h := norm_sub_norm_le ((2 : ℂ) - a) (1 - z)
    rw [norm_sub_rev (1 : ℂ) z, show (2 : ℂ) - a - (1 - z) = z + 1 - a by ring] at h
    linarith
  rw [outerChart_apply, h1, Planar.turn_of_ge (by norm_num) (key _ _ (by norm_num)),
    Planar.turn_of_ge (by norm_num) (key _ _ (by norm_num)),
    stretch_of_ge (by norm_num) (key _ _ (by norm_num))]

/-- Outside, the chart doubles. -/
theorem outerChart_outer {z : ℂ} (hz : 2 ≤ ‖z‖) : outerChart z = 2 * z := by
  have key : ∀ (a : ℂ) (m : ℝ), m + ‖a‖ ≤ 4 → m ≤ ‖2 * z - a‖ := fun a m hm => by
    have h := norm_sub_norm_le (2 * z) a
    rw [norm_mul, Complex.norm_ofNat] at h
    linarith
  rw [outerChart_apply, stretch_of_ge (by norm_num) (key _ _ (by norm_num)),
    Planar.turn_of_ge (by norm_num) (key _ _ (by norm_num)),
    Planar.turn_of_ge (by norm_num) (key _ _ (by norm_num)),
    stretch_of_ge (by norm_num) (key _ _ (by norm_num))]

/-- The outer piece. -/
def outerPiece : Set ℂ :=
  {w | ‖w‖ < 4 ∧ 2 < ‖w + 1‖ ∧ 1 / 2 < ‖w - 2‖}

/-- The chart carries the open pair of pants onto the outer piece. -/
theorem outerChart_mem_iff {z : ℂ} :
    outerChart z ∈ outerPiece ↔ z ∈ Planar.openHoledDisc 2 pantsHoles := by
  rw [Planar.mem_openHoledDisc_pants]
  have hinj := outerChart.injective
  refine ⟨fun ⟨h0, h1, h2⟩ => ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ => ⟨?_, ?_, ?_⟩⟩ <;> by_contra h
  · rw [outerChart_outer (not_lt.1 h), norm_mul, Complex.norm_ofNat] at h0
    linarith
  · rw [outerChart_left (not_lt.1 h), show 4 * z + 3 + 1 = 4 * (z + 1) by ring, norm_mul,
      Complex.norm_ofNat] at h1
    linarith
  · rw [outerChart_right (not_lt.1 h), show z + 1 - 2 = z - 1 by ring] at h2
    linarith
  · have hv : 2 ≤ ‖outerChart z / 2‖ := by
      rw [norm_div, Complex.norm_ofNat]
      linarith
    have e : outerChart (outerChart z / 2) = outerChart z := by
      rw [outerChart_outer hv]
      ring
    rw [← hinj e] at h0
    linarith
  · have hv : ‖(outerChart z + 1) / 4 - 1 + 1‖ ≤ 1 / 2 := by
      rw [sub_add_cancel, norm_div, Complex.norm_ofNat]
      linarith
    have e : outerChart ((outerChart z + 1) / 4 - 1) = outerChart z := by
      rw [outerChart_left hv]
      ring
    rw [hinj e] at hv
    linarith
  · have hv : ‖outerChart z - 1 - 1‖ ≤ 1 / 2 := by
      rw [show outerChart z - 1 - 1 = outerChart z - 2 by ring]
      linarith
    have e : outerChart (outerChart z - 1) = outerChart z := by
      rw [outerChart_right hv]
      ring
    rw [hinj e] at hv
    linarith

end Surface.FusionWitness
