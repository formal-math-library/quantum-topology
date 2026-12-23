import Canon.Lemmas.FurtherProofs.StokesIntegrality.Proofs.TetrahedronVolume
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.DoubleTwist.Potential
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.RepresentationVolume.CrossRatio
import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Shapes

/-!
# The volume of an octahedron is concave in its angles

The octahedra of the twist knots and the double twist knots have one shape `s = i exp (π i z)`.
With `g = TwistKnots.innerRate` the angles are `π Re z` and `Im g' z`, and the volume is concave in
them.

## Main definitions and results

* `KashaevVolumeConjecture.DoubleTwist.octahedronValue`: half the volume, in terms of the shape.
* `KashaevVolumeConjecture.DoubleTwist.shapeValue_le_tangent`: concavity.
-/

noncomputable section

open Complex Set KashaevVolumeConjecture.TwistKnots Hyperbolic
open WRT.FigureEightAsymptotics (lobDeriv)
open scoped Real ComplexConjugate

namespace KashaevVolumeConjecture.DoubleTwist

variable {z w : ℂ}

/-- The inner slope is odd. -/
theorem innerSlope_neg (z : ℂ) : innerSlope (-z) = -innerSlope z := by
  rw [innerSlope, innerSlope, mul_neg, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
  ring

/-- The inner slope is the derivative of the potential without twists, up to `2πi`. -/
theorem innerSlope_eq_potentialDeriv (z : ℂ) : innerSlope z = potentialDeriv 0 z + 2 * π * I := by
  rw [innerSlope, potentialDeriv]
  push_cast
  ring

/-- The exponential of the derivative in terms of the shape. -/
theorem exp_innerSlope (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) {s : ℂ}
    (hs : I * cexp (π * I * z) = s) : cexp (innerSlope z) = I * (s + 1) / (s - 1) := by
  have h := exp_potentialDeriv 0 hz
  rw [zpow_zero, mul_one, hs, Int.cast_zero] at h
  rw [innerSlope_eq_potentialDeriv, exp_add, exp_two_pi_mul_I, mul_one, ← h]

/-- The second derivative of the inner rate has negative real part. -/
theorem re_innerSlope_sub_mul_conj_neg (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (hw : w.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) (hne : z ≠ w) :
    ((innerSlope z - innerSlope w) * conj (z - w)).re < 0 := by
  have hπ := Real.pi_pos
  have hπc : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  obtain ⟨hz1, hz2⟩ := re_angle_mem hz
  obtain ⟨hw1, hw2⟩ := re_angle_mem hw
  have h1 := WRT.FigureEightAsymptotics.re_lobDeriv_sub_mul_conj_neg hw1 hz1 fun e => hne
    (mul_left_cancel₀ hπc (by linear_combination -2 * e))
  have h2 := WRT.FigureEightAsymptotics.re_lobDeriv_sub_mul_conj_neg hw2 hz2 fun e => hne
    (mul_left_cancel₀ hπc (by linear_combination 2 * e))
  have e : (innerSlope z - innerSlope w) * conj (z - w) =
      ((1 / π : ℝ) : ℂ) * ((lobDeriv (π / 4 + π * z / 2) - lobDeriv (π / 4 + π * w / 2)) *
        conj ((π : ℂ) / 4 + π * z / 2 - (π / 4 + π * w / 2)) +
      (lobDeriv (π / 4 - π * z / 2) - lobDeriv (π / 4 - π * w / 2)) *
        conj ((π : ℂ) / 4 - π * z / 2 - (π / 4 - π * w / 2))) := by
    simp only [innerSlope, map_sub, map_add, map_div₀, map_mul, conj_ofReal, map_ofNat]
    push_cast
    field_simp
    ring
  rw [e, re_ofReal_mul, add_re]
  exact mul_neg_of_pos_of_neg (by positivity) (add_neg h1 h2)

/-- On a horizontal line the level lies below its tangents. -/
theorem level_le_tangent (B : ℝ) {x : ℝ} (hw : w.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (hx : x ∈ Icc (-(1 / 2) : ℝ) (1 / 2)) :
    level B x w.im ≤ level B w.re w.im + (potentialDeriv B w).re * (x - w.re) := by
  have hd : HasDerivAt (fun x => level B x w.im) (potentialDeriv B w).re w.re := by
    have hl : HasDerivAt (fun z : ℂ => potential B (z + w.im * I)) (potentialDeriv B w)
        ((w.re : ℝ) : ℂ) := by
      have hu := hasDerivAt_potential (B := B) hw
      rw [← re_add_im w] at hu
      simpa using hu.comp_add_const ((w.re : ℝ) : ℂ) ((w.im : ℂ) * I)
    refine hl.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hw.1 hw.2] with y hy
    rw [re_potential (by simpa using hy)]
    simp
  have hc := (strictConcaveOn_level B w.im).concaveOn
  have hu := Ioo_subset_Icc_self hw
  rcases lt_trichotomy x w.re with hlt | rfl | hgt
  · have := hc.le_slope_of_hasDerivAt hx hu hlt hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hlt)] at this
    linarith
  · linarith
  · have := hc.slope_le_of_hasDerivAt hu hx hgt hd
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hgt)] at this
    linarith

/-- **The volume of an octahedron is concave in its angles**: it lies below its tangents. -/
theorem shapeValue_le_tangent (hz : z.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2))
    (hw : w.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    shapeValue z ≤ shapeValue w + π * ((innerSlope w).re * (z.re - w.re) +
      w.im * ((innerSlope z).im - (innerSlope w).im)) := by
  have hπ := Real.pi_pos
  have h1 := level_add_le (B := 0) hz rfl w.im
  have h2 := level_le_tangent 0 hw (Ioo_subset_Icc_self hz)
  have e : ∀ z, innerSlope z = potentialDeriv 0 z + 2 * π * I := innerSlope_eq_potentialDeriv
  rw [shapeValue, shapeValue, blochWigner_add_blochWigner 0 hz, blochWigner_add_blochWigner 0 hw,
    re_potential hz, re_potential hw, e, e]
  simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im, re_ofNat, im_ofNat]
  nlinarith [mul_le_mul_of_nonneg_left (h1.trans (add_le_add_left h2 _)) hπ.le]

/-- Half the volume of the octahedron with the shape `s`. -/
def octahedronValue (s : ℂ) : ℝ :=
  blochWigner s + blochWigner (-s⁻¹)

/-- The value of the octahedron changes its sign under complex conjugation. -/
theorem octahedronValue_conj (s : ℂ) : octahedronValue (conj s) = -octahedronValue s := by
  rw [octahedronValue, octahedronValue, ← map_inv₀, ← map_neg, blochWigner_conj, blochWigner_conj]
  ring

/-- The value in the coordinate of the strip. -/
theorem octahedronValue_shape (z : ℂ) : octahedronValue (I * cexp (π * I * z)) = shapeValue z := by
  rw [octahedronValue, shapeValue, exp_neg, mul_inv, inv_I]
  ring_nf

/-- The value of an octahedron is at most that of the regular one. -/
theorem octahedronValue_mem {s : ℂ} (hs : 0 ≤ s.im) :
    octahedronValue s ∈ Icc 0 (shapeValue 0) := by
  have h0 : ∀ {s : ℂ}, 0 ≤ s.im → 0 ≤ octahedronValue s := fun {s} hs => by
    refine add_nonneg (FurtherProofs.StokesIntegrality.blochWigner_nonneg hs)
      (FurtherProofs.StokesIntegrality.blochWigner_nonneg ?_)
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_nonneg hs (normSq_nonneg s)
  refine ⟨h0 hs, ?_⟩
  rcases hs.eq_or_lt with h | h
  · refine le_trans ?_ (octahedronValue_shape 0 ▸ h0 (im_shape_pos (by simp)).le)
    rw [← neg_neg (octahedronValue s), ← octahedronValue_conj, neg_nonpos]
    exact h0 (by simp [← h])
  · obtain ⟨z, hz, rfl⟩ := exists_coordinate h
    have h1 := shapeValue_le_tangent (w := 0) hz (by simp)
    have h2 : innerSlope 0 = 0 := by simp [innerSlope]
    rw [octahedronValue_shape]
    simpa [h2] using h1

end KashaevVolumeConjecture.DoubleTwist

end
