import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.Handlebody
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.ArcDegree
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.ClassicalValue
import Canon.Other.Proofs.Lemmas.Skein.TwicePuncturedDisc.SpaceCriteria

/-!
# Annulus coordinates in the twice-punctured disc

The map `discCoordInv` carries the unit disc to the disc of radius four, zero to the left puncture
and `4 / 5` to the right one. With `v = -ρ e ^ (2 π i U)` the twice-punctured disc is an annulus
without one point in the coordinates `U` modulo one and `0 < ρ < 1`, as the handlebody around the
chord sees it: the ray from the left puncture to the rim is `U = 0`, the segment between the
punctures is the part `ρ < 4 / 5` of `U = 1 / 2`.

## Main definitions

* `Canon.PretzelTwoThree.annulusPoint`: the point with given coordinates.

## Main results

* `Canon.PretzelTwoThree.linearIndependent_deriv_annulusPoint`
-/

noncomputable section

open Real Set Function
open scoped Manifold ContDiff
open Canon.Skein Canon.Skein.TwicePuncturedDisc

namespace Canon.PretzelTwoThree

/-- The coordinate of the unit disc of the point with annulus coordinates `U`, `ρ`. -/
def annulusCoord (U ρ : ℝ) : ℂ := -(ρ : ℂ) * Complex.exp ((2 * π * U : ℝ) * Complex.I)

/-- The planar point with annulus coordinates `U`, `ρ`. -/
def annulusPoint (U ρ : ℝ) : ℝ × ℝ :=
  Complex.equivRealProdCLM (discCoordInv (annulusCoord U ρ))

variable {U U' ρ ρ' : ℝ}

lemma re_annulusCoord (U ρ : ℝ) : (annulusCoord U ρ).re = -ρ * cos (2 * π * U) := by
  rw [annulusCoord, neg_mul, Complex.neg_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    neg_mul]

lemma im_annulusCoord (U ρ : ℝ) : (annulusCoord U ρ).im = -ρ * sin (2 * π * U) := by
  rw [annulusCoord, neg_mul, Complex.neg_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
    neg_mul]

lemma normSq_annulusCoord (U ρ : ℝ) : Complex.normSq (annulusCoord U ρ) = ρ ^ 2 := by
  rw [Complex.normSq_apply, re_annulusCoord, im_annulusCoord]
  linear_combination ρ ^ 2 * sin_sq_add_cos_sq (2 * π * U)

lemma two_sub_annulusCoord_ne_zero (hρ : ρ ∈ Ioo (0 : ℝ) 1) : 2 - annulusCoord U ρ ≠ 0 :=
  two_sub_ne_zero (by
    rw [annulusCoord, norm_mul, norm_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.1.le]
    exact hρ.2)

/-- The two planar coordinates, cleared of the denominator. -/
lemma annulusPoint_mul (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ((annulusPoint U ρ).1 + 2) * (4 + 4 * ρ * cos (2 * π * U) + ρ ^ 2) =
        -6 * ρ * (2 * cos (2 * π * U) + ρ) ∧
      (annulusPoint U ρ).2 * (4 + 4 * ρ * cos (2 * π * U) + ρ ^ 2) =
        -12 * ρ * sin (2 * π * U) := by
  set v := annulusCoord U ρ with hv
  have h := two_sub_annulusCoord_ne_zero (U := U) hρ
  have e : discCoordInv v * (2 - v) = 8 * v - 4 := div_mul_cancel₀ _ h
  set z := discCoordInv v with hz
  have hP : annulusPoint U ρ = (z.re, z.im) := rfl
  rw [hP]
  have e₁ := congrArg Complex.re e
  have e₂ := congrArg Complex.im e
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.re_ofNat,
    Complex.im_ofNat, hv, re_annulusCoord, im_annulusCoord] at e₁ e₂
  have hc := sin_sq_add_cos_sq (2 * π * U)
  constructor
  · linear_combination (2 + ρ * cos (2 * π * U)) * e₁ + (ρ * sin (2 * π * U)) * e₂ +
      (-(z.re + 8) * ρ ^ 2) * hc
  · linear_combination (2 + ρ * cos (2 * π * U)) * e₂ - (ρ * sin (2 * π * U)) * e₁ -
      (z.im * ρ ^ 2) * hc

lemma annulusDenom_pos (hρ : ρ ∈ Ioo (0 : ℝ) 1) : 0 < 4 + 4 * ρ * cos (2 * π * U) + ρ ^ 2 := by
  nlinarith [neg_one_le_cos (2 * π * U), hρ.1, hρ.2, mul_pos (sub_pos.2 hρ.2) hρ.1]

/-- At an angle that is a multiple of a half turn the cosine is `±1`, and conversely. -/
lemma sin_two_pi_mul_eq_zero_iff : sin (2 * π * U) = 0 ↔
    (∃ k : ℤ, U = k) ∨ ∃ k : ℤ, U = 1 / 2 + k := by
  rw [Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨m, hm⟩
    have hU : (m : ℝ) = 2 * U := by
      have h2 : π * (m : ℝ) = π * (2 * U) := by linarith
      exact mul_left_cancel₀ pi_ne_zero h2
    rcases m.even_or_odd' with ⟨k, rfl | rfl⟩
    · exact .inl ⟨k, by push_cast at hU; linarith⟩
    · exact .inr ⟨k, by push_cast at hU; linarith⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨2 * k, by push_cast; ring⟩
    · exact ⟨2 * k + 1, by push_cast; ring⟩

lemma cos_two_pi_mul_int (k : ℤ) : cos (2 * π * k) = 1 := by
  rw [mul_comm, cos_int_mul_two_pi]

lemma cos_two_pi_mul_half_add_int (k : ℤ) : cos (2 * π * (1 / 2 + k)) = -1 := by
  rw [show 2 * π * (1 / 2 + k) = π + k * (2 * π) by ring, cos_add_int_mul_two_pi, cos_pi]

/-- The points with coordinates in the annulus, other than the one of the right puncture, lie in
the disc. -/
theorem annulusPoint_mem (hρ : ρ ∈ Ioo (0 : ℝ) 1) (h : ρ = 4 / 5 → ∀ k : ℤ, U ≠ 1 / 2 + k) :
    annulusPoint U ρ ∈ twicePuncturedDisc := by
  obtain ⟨e₁, e₂⟩ := annulusPoint_mul (U := U) hρ
  set P := annulusPoint U ρ
  set D := 4 + 4 * ρ * cos (2 * π * U) + ρ ^ 2 with hD
  have hD0 : 0 < D := annulusDenom_pos hρ
  have hc := sin_sq_add_cos_sq (2 * π * U)
  refine mem_twicePuncturedDisc.2 ⟨?_, fun e => ?_, fun e => ?_⟩
  · have key : (P.1 ^ 2 + P.2 ^ 2 - 16) * D ^ 2 = 48 * (ρ ^ 2 - 1) * D := by
      have a : P.1 * D = -6 * ρ * (2 * cos (2 * π * U) + ρ) - 2 * D := by linarith
      linear_combination (P.1 * D + (-6 * ρ * (2 * cos (2 * π * U) + ρ) - 2 * D)) * a +
        (P.2 * D - 12 * ρ * sin (2 * π * U)) * e₂ + 144 * ρ ^ 2 * hc
    have : (P.1 ^ 2 + P.2 ^ 2 - 16) * D ^ 2 < 0 := by
      rw [key]
      exact mul_neg_of_neg_of_pos (by nlinarith [hρ.1, hρ.2]) hD0
    nlinarith [sq_nonneg D]
  · rw [e] at e₁ e₂
    have hs : sin (2 * π * U) = 0 := by
      rcases mul_eq_zero.1 (show 12 * ρ * sin (2 * π * U) = 0 by linarith) with h' | h'
      · linarith [hρ.1]
      · exact h'
    rcases sin_two_pi_mul_eq_zero_iff.1 hs with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · simp only [hD, cos_two_pi_mul_int] at e₁
      nlinarith [hρ.1]
    · simp only [hD, cos_two_pi_mul_half_add_int] at e₁
      have : (ρ - 4 / 5) * (ρ - 2) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact h (by linarith) k rfl
      · linarith [hρ.2]
  · rw [e] at e₁ e₂
    norm_num at e₁ e₂
    rcases e₁ with h' | h'
    · linarith [hρ.1]
    · rcases e₂ with h'' | h''
      · linarith [hρ.1]
      · nlinarith [hρ.1, hρ.2]

/-- Equal points have equal radius and angles that differ by an integer. -/
theorem annulusPoint_eq_iff (hρ : ρ ∈ Ioo (0 : ℝ) 1) (hρ' : ρ' ∈ Ioo (0 : ℝ) 1) :
    annulusPoint U ρ = annulusPoint U' ρ' ↔ ρ = ρ' ∧ ∃ k : ℤ, U' = U + k := by
  constructor
  · intro e
    have e' := Complex.equivRealProdCLM.injective e
    rw [discCoordInv, discCoordInv, div_eq_div_iff (two_sub_annulusCoord_ne_zero hρ)
      (two_sub_annulusCoord_ne_zero hρ')] at e'
    have hv : annulusCoord U ρ = annulusCoord U' ρ' := by linear_combination e' / 12
    have hn := congrArg Complex.normSq hv
    rw [normSq_annulusCoord, normSq_annulusCoord] at hn
    obtain rfl : ρ = ρ' := (sq_eq_sq₀ hρ.1.le hρ'.1.le).1 hn
    refine ⟨rfl, Skein.TwicePuncturedDisc.exists_int_of_cos_sin ?_ ?_⟩
    · have := congrArg Complex.re hv
      rw [re_annulusCoord, re_annulusCoord] at this
      exact mul_left_cancel₀ (neg_ne_zero.2 hρ.1.ne') this
    · have := congrArg Complex.im hv
      rw [im_annulusCoord, im_annulusCoord] at this
      exact mul_left_cancel₀ (neg_ne_zero.2 hρ.1.ne') this
  · rintro ⟨rfl, k, rfl⟩
    rw [annulusPoint, annulusPoint, annulusCoord, annulusCoord,
      show ((2 * π * (U + k) : ℝ) : ℂ) * Complex.I =
        (2 * π * U : ℝ) * Complex.I + k * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- The ray from the left puncture is the angle zero. -/
theorem toDisc_annulusPoint_mem_leftRay_iff (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (h : ρ = 4 / 5 → ∀ k : ℤ, U ≠ 1 / 2 + k) :
    toDisc (annulusPoint U ρ) ∈ leftRay ↔ ∃ k : ℤ, U = k := by
  obtain ⟨e₁, e₂⟩ := annulusPoint_mul (U := U) hρ
  have hD := annulusDenom_pos (U := U) hρ
  simp only [leftRay, Set.mem_ofPred_eq, coe_toDisc (annulusPoint_mem hρ h)]
  constructor
  · rintro ⟨h₂, h₁⟩
    rw [h₂, zero_mul] at e₂
    rcases sin_two_pi_mul_eq_zero_iff.1 ((mul_eq_zero.1 e₂.symm).resolve_left
      (by linarith [hρ.1])) with hk | ⟨k, rfl⟩
    · exact hk
    · rw [cos_two_pi_mul_half_add_int] at e₁ hD
      nlinarith [mul_neg_of_neg_of_pos (by linarith : (annulusPoint _ ρ).1 + 2 < 0) hD,
        hρ.1, hρ.2]
  · rintro ⟨k, rfl⟩
    rw [(sin_two_pi_mul_eq_zero_iff.2 (.inl ⟨k, rfl⟩)), mul_zero] at e₂
    refine ⟨(mul_eq_zero.1 e₂).resolve_right hD.ne', ?_⟩
    rw [cos_two_pi_mul_int] at e₁ hD
    by_contra hge
    nlinarith [mul_nonneg (by linarith : 0 ≤ (annulusPoint _ ρ).1 + 2) hD.le, hρ.1, hρ.2]

/-- The segment between the punctures is the inner part of the angle one half. -/
theorem toDisc_annulusPoint_mem_middleSegment_iff (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (h : ρ = 4 / 5 → ∀ k : ℤ, U ≠ 1 / 2 + k) :
    toDisc (annulusPoint U ρ) ∈ middleSegment ↔ ρ < 4 / 5 ∧ ∃ k : ℤ, U = 1 / 2 + k := by
  obtain ⟨e₁, e₂⟩ := annulusPoint_mul (U := U) hρ
  have hD := annulusDenom_pos (U := U) hρ
  simp only [middleSegment, Set.mem_ofPred_eq, coe_toDisc (annulusPoint_mem hρ h), abs_lt]
  constructor
  · rintro ⟨h₂, h₁, h₁'⟩
    rw [h₂, zero_mul] at e₂
    rcases sin_two_pi_mul_eq_zero_iff.1 ((mul_eq_zero.1 e₂.symm).resolve_left
      (by linarith [hρ.1])) with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [cos_two_pi_mul_int] at e₁ hD
      nlinarith [mul_pos (by linarith : 0 < (annulusPoint _ ρ).1 + 2) hD, hρ.1, hρ.2]
    · refine ⟨?_, k, rfl⟩
      rw [cos_two_pi_mul_half_add_int] at e₁ hD
      have hp := mul_lt_mul_of_pos_right (by linarith : (annulusPoint _ ρ).1 + 2 < 4) hD
      rw [e₁] at hp
      nlinarith [hρ.2]
  · rintro ⟨hlt, k, rfl⟩
    rw [(sin_two_pi_mul_eq_zero_iff.2 (.inr ⟨k, rfl⟩)), mul_zero] at e₂
    rw [cos_two_pi_mul_half_add_int] at e₁ hD e₂
    refine ⟨(mul_eq_zero.1 e₂).resolve_right hD.ne', ?_, ?_⟩ <;> by_contra hge
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg
        (by linarith : (annulusPoint (1 / 2 + (k : ℝ)) ρ).1 + 2 ≤ 0) hD.le, hρ.1, hρ.2]
    · nlinarith [mul_le_mul_of_nonneg_right
        (by linarith : 4 ≤ (annulusPoint (1 / 2 + (k : ℝ)) ρ).1 + 2) hD.le, hρ.1, hρ.2]

/-- In the plane without `0` and `1` the sign of the height is that of minus the sine, and on the
axis a point is left of `0` at the angle zero, and right of `0` at one half. -/
theorem toAxisPlane_annulusPoint (hρ : ρ ∈ Ioo (0 : ℝ) 1)
    (h : ρ = 4 / 5 → ∀ k : ℤ, U ≠ 1 / 2 + k) :
    (sin (2 * π * U) ≤ 0 → 0 ≤ (toAxisPlane (toDisc (annulusPoint U ρ))).1.im) ∧
      (0 ≤ sin (2 * π * U) → (toAxisPlane (toDisc (annulusPoint U ρ))).1.im ≤ 0) ∧
      ((∃ k : ℤ, U = k) → (toAxisPlane (toDisc (annulusPoint U ρ))).1.re < 0) ∧
      ((∃ k : ℤ, U = 1 / 2 + k) → 0 < (toAxisPlane (toDisc (annulusPoint U ρ))).1.re ∧
        ((ρ < 4 / 5 → (toAxisPlane (toDisc (annulusPoint U ρ))).1.re < 1) ∧
          (4 / 5 < ρ → 1 < (toAxisPlane (toDisc (annulusPoint U ρ))).1.re))) := by
  obtain ⟨e₁, e₂⟩ := annulusPoint_mul (U := U) hρ
  have hD := annulusDenom_pos (U := U) hρ
  have hre : (toAxisPlane (toDisc (annulusPoint U ρ))).1.re = ((annulusPoint U ρ).1 + 2) / 4 := by
    show (((toDisc (annulusPoint U ρ) : ℝ × ℝ).1 + 2) / 4) = _
    rw [coe_toDisc (annulusPoint_mem hρ h)]
  have him : (toAxisPlane (toDisc (annulusPoint U ρ))).1.im = (annulusPoint U ρ).2 / 4 := by
    show (toDisc (annulusPoint U ρ) : ℝ × ℝ).2 / 4 = _
    rw [coe_toDisc (annulusPoint_mem hρ h)]
  simp only [hre, him]
  refine ⟨fun hs => ?_, fun hs => ?_, ?_, ?_⟩
  · by_contra hlt
    nlinarith [mul_neg_of_neg_of_pos (by linarith : (annulusPoint U ρ).2 < 0) hD,
      mul_nonpos_of_nonneg_of_nonpos hρ.1.le hs]
  · by_contra hlt
    nlinarith [mul_pos (by linarith : 0 < (annulusPoint U ρ).2) hD, mul_nonneg hρ.1.le hs]
  · rintro ⟨k, rfl⟩
    rw [cos_two_pi_mul_int] at e₁ hD
    by_contra hge
    nlinarith [mul_nonneg (by linarith : 0 ≤ (annulusPoint (k : ℝ) ρ).1 + 2) hD.le, hρ.1]
  · rintro ⟨k, rfl⟩
    rw [cos_two_pi_mul_half_add_int] at e₁ hD
    set a := (annulusPoint (1 / 2 + (k : ℝ)) ρ).1 + 2 with ha
    refine ⟨?_, fun hlt => ?_, fun hlt => ?_⟩ <;> by_contra hge
    · nlinarith [mul_nonpos_of_nonpos_of_nonneg (by linarith : a ≤ 0) hD.le, hρ.1, hρ.2]
    · nlinarith [mul_le_mul_of_nonneg_right (by linarith : 4 ≤ a) hD.le, hρ.1, hρ.2]
    · nlinarith [mul_le_mul_of_nonneg_right (by linarith : a ≤ 4) hD.le, hρ.1, hρ.2]

section Velocity

variable {u r : ℝ → ℝ} {u' r' t : ℝ}

/-- The velocity of a curve given in annulus coordinates. -/
theorem hasDerivAt_annulusPoint (hu : HasDerivAt u u' t) (hr : HasDerivAt r r' t)
    (ht : r t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s => annulusPoint (u s) (r s))
      (Complex.equivRealProdCLM (-12 * Complex.exp ((2 * π * u t : ℝ) * Complex.I) /
        (2 - annulusCoord (u t) (r t)) ^ 2 * (r' + 2 * π * r t * u' * Complex.I))) t := by
  have hv : HasDerivAt (fun s => annulusCoord (u s) (r s))
      (-(Complex.exp ((2 * π * u t : ℝ) * Complex.I) *
        (r' + 2 * π * r t * u' * Complex.I))) t := by
    refine (hr.ofReal_comp.neg.mul
      ((hu.const_mul (2 * π)).ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_
    simp only [Pi.neg_apply]
    push_cast
    ring
  have hne := two_sub_annulusCoord_ne_zero (U := u t) ht
  refine Complex.equivRealProdCLM.hasFDerivAt.comp_hasDerivAt t
    ((((hv.const_mul (8 : ℂ)).sub_const 4).div (hv.const_sub 2) hne).congr_deriv ?_)
  field_simp
  ring

/-- Curves that cross in annulus coordinates cross in the disc. -/
theorem linearIndependent_deriv_annulusPoint {u₁ r₁ : ℝ → ℝ} {u₁' r₁' s : ℝ}
    (hu : HasDerivAt u u' t) (hr : HasDerivAt r r' t) (ht : r t ∈ Ioo (0 : ℝ) 1)
    (hu₁ : HasDerivAt u₁ u₁' s) (hr₁ : HasDerivAt r₁ r₁' s)
    (he : annulusPoint (u t) (r t) = annulusPoint (u₁ s) (r₁ s)) (hs : r₁ s ∈ Ioo (0 : ℝ) 1)
    (hcross : u' * r₁' - u₁' * r' ≠ 0) :
    LinearIndependent ℝ ![deriv (fun x => annulusPoint (u x) (r x)) t,
      deriv (fun x => annulusPoint (u₁ x) (r₁ x)) s] := by
  obtain ⟨hρ, k, hk⟩ := (annulusPoint_eq_iff ht hs).1 he
  rw [(hasDerivAt_annulusPoint hu hr ht).deriv, (hasDerivAt_annulusPoint hu₁ hr₁ hs).deriv]
  have hexp : Complex.exp ((2 * π * u₁ s : ℝ) * Complex.I) =
      Complex.exp ((2 * π * u t : ℝ) * Complex.I) := by
    rw [hk, show ((2 * π * (u t + k) : ℝ) : ℂ) * Complex.I =
      (2 * π * u t : ℝ) * Complex.I + k * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcoord : annulusCoord (u₁ s) (r₁ s) = annulusCoord (u t) (r t) := by
    rw [annulusCoord, annulusCoord, hexp, hρ]
  rw [hexp, hcoord]
  set W := -12 * Complex.exp ((2 * π * u t : ℝ) * Complex.I) /
    (2 - annulusCoord (u t) (r t)) ^ 2
  have hW : W ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    (pow_ne_zero _ (two_sub_annulusCoord_ne_zero ht))
  rw [LinearIndependent.pair_iff]
  intro a b hab
  rw [← map_smul, ← map_smul, ← map_add, Complex.real_smul, Complex.real_smul,
    ← mul_left_comm W, ← mul_left_comm W, ← mul_add, map_eq_zero_iff _
      Complex.equivRealProdCLM.injective, mul_eq_zero, or_iff_right hW, Complex.ext_iff] at hab
  simp at hab
  rw [← hρ] at hab
  obtain ⟨h₁, h₂⟩ := hab
  have hpr : (2 * π * r t) ≠ 0 := mul_ne_zero two_pi_pos.ne' ht.1.ne'
  have h₂' : a * u' + b * u₁' = 0 :=
    (mul_eq_zero.1 (show (2 * π * r t) * (a * u' + b * u₁') = 0 by
      linear_combination h₂)).resolve_left hpr
  exact ⟨(mul_eq_zero.1 (show a * (u' * r₁' - u₁' * r') = 0 by
      linear_combination r₁' * h₂' - u₁' * h₁)).resolve_right hcross,
    (mul_eq_zero.1 (show b * (u' * r₁' - u₁' * r') = 0 by
      linear_combination u' * h₁ - r' * h₂')).resolve_right hcross⟩

/-- A curve that moves in annulus coordinates moves in the disc. -/
theorem deriv_annulusPoint_ne_zero (hu : HasDerivAt u u' t) (hr : HasDerivAt r r' t)
    (ht : r t ∈ Ioo (0 : ℝ) 1) (h : u' ≠ 0 ∨ r' ≠ 0) :
    deriv (fun x => annulusPoint (u x) (r x)) t ≠ 0 := by
  rw [(hasDerivAt_annulusPoint hu hr ht).deriv, ne_eq,
    map_eq_zero_iff _ Complex.equivRealProdCLM.injective, mul_eq_zero, not_or]
  refine ⟨div_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _))
    (pow_ne_zero _ (two_sub_annulusCoord_ne_zero ht)), fun e => ?_⟩
  simp [Complex.ext_iff, pi_ne_zero, ht.1.ne'] at e
  exact h.elim (absurd e.2) (absurd e.1)

/-- A curve that crosses the angle zero crosses the axis there. -/
theorem deriv_annulusPoint_snd_ne_zero (hu : HasDerivAt u u' t) (hr : HasDerivAt r r' t)
    (ht : r t ∈ Ioo (0 : ℝ) 1) (hk : ∃ k : ℤ, u t = k) (h : u' ≠ 0) :
    deriv (fun x => (annulusPoint (u x) (r x)).2) t ≠ 0 := by
  have hd := (hasFDerivAt_snd (𝕜 := ℝ)
    (p := annulusPoint (u t) (r t))).comp_hasDerivAt t (hasDerivAt_annulusPoint hu hr ht)
  rw [show deriv (fun x => (annulusPoint (u x) (r x)).2) t = _ from hd.deriv]
  obtain ⟨k, hk⟩ := hk
  have hexp : Complex.exp ((2 * π * u t : ℝ) * Complex.I) = 1 := by
    rw [hk, show ((2 * π * (k : ℝ) : ℝ) : ℂ) * Complex.I = k * (2 * π * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  have hq : (2 - annulusCoord (u t) (r t)) = ((2 + r t : ℝ) : ℂ) := by
    rw [annulusCoord, hexp]; push_cast; ring
  rw [hexp, hq, show (-12 * 1 / ((2 + r t : ℝ) : ℂ) ^ 2) = ((-12 / (2 + r t) ^ 2 : ℝ) : ℂ) by
    push_cast; ring]
  simp only [ContinuousLinearMap.coe_snd', Complex.equivRealProdCLM_apply, Complex.im_ofReal_mul]
  refine mul_ne_zero (div_ne_zero (by norm_num) (pow_ne_zero _ (by linarith [ht.1]))) ?_
  simp [pi_ne_zero, ht.1.ne', h]

end Velocity

end Canon.PretzelTwoThree

end
