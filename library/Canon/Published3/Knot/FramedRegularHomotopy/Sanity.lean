import Canon.Lemmas.Knot.AlexanderOne.FramedCurve
import Canon.Published3.Knot.FramedRegularHomotopy
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Tests for regular homotopy of framed closed curves

In 3-space the relation is symmetric and transitive. A circle that is run an odd number of times,
with the vertical field, is regularly homotopic to the round circle, and so is every knot with a
field of even self-linking number. In the plane the circle with the outward field is not regularly
homotopic to the circle with the inward field. The curves and the fields have to close up.
-/

namespace Published3.FramedRegularHomotopySanity

open scoped ContDiff ComplexConjugate
open Published3.FramedCurve

section Space

open Knot Knot.AlexanderOne

variable {c w c' w' c'' w'' : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- In 3-space two vectors are linearly independent if their cross product is not zero. -/
private theorem cross_ne_zero_iff (x y : EuclideanSpace ℝ (Fin 3)) :
    cross x y ≠ 0 ↔ LinearIndependent ℝ ![x, y] := by
  have h1 : cross x y = WithLp.toLp 2 (crossProduct x.ofLp y.ofLp) := by
    rw [cross, cross_apply]
  have h2 : LinearIndependent ℝ ![x, y] ↔ LinearIndependent ℝ ![x.ofLp, y.ofLp] := by
    rw [LinearIndependent.pair_iff, LinearIndependent.pair_iff]
    exact forall₂_congr fun s t => imp_congr_left (WithLp.ofLp_eq_zero 2).symm
  rw [h1, h2, ← crossProduct_ne_zero_iff_linearIndependent, ne_eq, ne_eq, WithLp.toLp_eq_zero]

/-- The library's deformability through framed curves. -/
private theorem isFramedHomotopic_iff :
    IsFramedHomotopic c w c' w' ↔ IsRegularlyHomotopic c w c' w' := by
  constructor
  · rintro ⟨Γ, W, h, h0, h1⟩
    exact ⟨Γ, W, ⟨h.1, h.2, h.3, h.4, fun s t => (cross_ne_zero_iff _ _).1 (h.5 s t)⟩, h0 0 le_rfl,
      h1 1 le_rfl⟩
  · rintro ⟨Γ, W, h, h0, h1⟩
    exact isFramedHomotopic_of_family h.1 h.2 h.3 h.4
      (fun s _ t => (cross_ne_zero_iff _ _).2 (h.5 s t)) h0 h1

/-- Property. The relation is symmetric. -/
theorem symm (h : IsRegularlyHomotopic c w c' w') : IsRegularlyHomotopic c' w' c w :=
  isFramedHomotopic_iff.1 (isFramedHomotopic_iff.2 h).symm

/-- Property. The relation is transitive. -/
theorem trans (h : IsRegularlyHomotopic c w c' w') (h' : IsRegularlyHomotopic c' w' c'' w'') :
    IsRegularlyHomotopic c w c'' w'' :=
  isFramedHomotopic_iff.1 ((isFramedHomotopic_iff.2 h).trans (isFramedHomotopic_iff.2 h'))

/-- Example. With the vertical field, the circle that is run an odd number of times is regularly
homotopic to the round circle. -/
theorem circle_odd (m : ℕ) :
    IsRegularlyHomotopic
      (fun t => (!₂[Real.cos ((2 * m + 1 : ℕ) * t), Real.sin ((2 * m + 1 : ℕ) * t), 0] :
        EuclideanSpace ℝ (Fin 3))) (fun _ => !₂[0, 0, 1])
      (fun t => !₂[Real.cos t, Real.sin t, 0]) fun _ => !₂[0, 0, 1] := by
  have h := isFramedHomotopic_iff.1 (isFramedHomotopic_circle_odd m)
  have h1 : circleCurve 1 = fun t => !₂[Real.cos t, Real.sin t, 0] := by
    funext t
    simp [circleCurve]
  rwa [h1] at h

/-- Property. A knot with a field of even self-linking number is regularly homotopic to the round
circle with the vertical field. -/
theorem knot_of_even (K : FramedLink (EuclideanSpace ℝ (Fin 3)) 1) {z : ℤ}
    (hK : K.IsSelfLinkingNumber z) (hz : Even z) :
    IsRegularlyHomotopic (K.toFun 0) (K.framing 0) (fun t => !₂[Real.cos t, Real.sin t, 0])
      fun _ => !₂[0, 0, 1] := by
  have h := isFramedHomotopic_iff.1 (isFramedHomotopic_circle_of_selfLinking_even K hK hz).symm
  have h1 : circleCurve 1 = fun t => !₂[Real.cos t, Real.sin t, 0] := by
    funext t
    simp [circleCurve]
  rwa [h1] at h

end Space

section Plane

open Complex

/-- The unit circle has the velocity `i e^{it}`. -/
theorem deriv_circle (t : ℝ) : deriv (fun t : ℝ => exp (t * I)) t = I * exp (t * I) := by
  have h : HasDerivAt (fun t : ℝ => exp (t * I)) (exp (t * I) * (1 * I)) t :=
    (((hasDerivAt_id t).ofReal_comp).mul_const I).cexp
  rw [h.deriv, one_mul, mul_comm]

/-- Example. The outward field of the unit circle can be turned and stretched, as long as it does
not become tangent: this is the regular homotopy to the field `(2 + i) e^{it}`. -/
theorem isRegularHomotopy_circle :
    IsRegularHomotopy (fun _ t : ℝ => exp (t * I)) fun s t =>
      (1 + s ^ 2 + s * I) * exp (t * I) := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => exp (p.2 * I) :=
    ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
  have hp : Function.Periodic (fun t : ℝ => exp (t * I)) (2 * Real.pi) := fun t => by
    simp [add_mul, exp_add, exp_two_pi_mul_I]
  refine ⟨hs, ((contDiff_const.add (hr.pow 2)).add (hr.mul contDiff_const)).mul hs, fun _ => hp,
    fun s t => congrArg _ (hp t), fun s t => ?_⟩
  rw [deriv_circle, LinearIndependent.pair_iff]
  intro a b h
  have h1 : ((b * (1 + s ^ 2) : ℝ) + (a + b * s : ℝ) * I) * exp (t * I) = 0 := by
    rw [← h, real_smul, real_smul]
    push_cast
    ring
  have key : ∀ x y : ℝ, (x : ℂ) + y * I = 0 → x = 0 ∧ y = 0 := fun x y h =>
    ⟨by simpa using congrArg re h, by simpa using congrArg im h⟩
  obtain ⟨h2, h3⟩ := key _ _ ((mul_eq_zero.1 h1).resolve_right (exp_ne_zero _))
  have h4 : b = 0 := (mul_eq_zero.1 h2).resolve_right (by positivity)
  exact ⟨by simpa [h4] using h3, h4⟩

/-- A function with a jump is not continuous. -/
theorem not_continuous_jump {a b : ℂ} (hab : a ≠ b) :
    ¬ Continuous fun s : ℝ => if s ≤ 0 then a else b := by
  intro h
  have h1 : (fun s : ℝ => if s ≤ 0 then a else b) ⁻¹' {b} = Set.Ioi 0 := by
    ext s
    rcases le_or_gt s 0 with hs | hs
    · simp [hs, hab]
    · simp [hs, hs.not_ge]
  have h2 : IsClosed (Set.Ioi (0 : ℝ)) := h1 ▸ isClosed_singleton.preimage h
  have h3 : (0 : ℝ) ∈ closure (Set.Ioi 0) := closure_Ioi (0 : ℝ) ▸ Set.self_mem_Ici
  exact lt_irrefl (0 : ℝ) (h2.closure_eq.subset h3)

/-- Non-example. The curves of a regular homotopy do not jump. -/
theorem not_isRegularHomotopy_curve :
    ¬ IsRegularHomotopy (fun s t : ℝ => (if s ≤ 0 then 0 else 1) + exp (t * I))
      fun _ t => exp (t * I) := fun h => by
  have h1 : Continuous fun s : ℝ => (if s ≤ 0 then (0 : ℂ) else 1) + exp ((0 : ℝ) * I) :=
    h.contDiff_curve.continuous.comp (continuous_id.prodMk continuous_const)
  refine not_continuous_jump zero_ne_one ((h1.sub (continuous_const (y := exp ((0 : ℝ) * I)))).congr
    fun s => ?_)
  simp

/-- Non-example. The fields of a regular homotopy do not jump. -/
theorem not_isRegularHomotopy_field :
    ¬ IsRegularHomotopy (fun _ t : ℝ => exp (t * I)) fun s t =>
      (if s ≤ 0 then 1 else 2) * exp (t * I) := fun h => by
  have h1 : Continuous fun s : ℝ => (if s ≤ 0 then (1 : ℂ) else 2) * exp ((0 : ℝ) * I) :=
    h.contDiff_field.continuous.comp (continuous_id.prodMk continuous_const)
  exact not_continuous_jump (by norm_num : (1 : ℂ) ≠ 2) (by simpa using h1)

/-- Non-example. The curves of a regular homotopy are closed, and a straight line is not. -/
theorem not_isRegularHomotopy_line : ¬ IsRegularHomotopy (fun _ t : ℝ => (t : ℂ)) fun _ _ => I :=
  fun h => by simpa [Real.pi_ne_zero] using h.periodic_curve 0 0

/-- Non-example. The fields of a regular homotopy return to their first vector, and a normal field
of the unit circle in 3-space that makes half a turn does not. -/
theorem not_isRegularHomotopy_halfTurn :
    ¬ IsRegularHomotopy (fun _ t : ℝ => (exp (t * I), (0 : ℝ))) fun _ t =>
      (Real.cos (t / 2) * exp (t * I), Real.sin (t / 2)) := fun h => by
  have h1 := congrArg (fun v : ℂ × ℝ => v.1.re) (h.periodic_field 0 0)
  norm_num [exp_two_pi_mul_I] at h1

/-- Non-example. In the plane the unit circle with the outward field is not regularly homotopic to
the unit circle with the inward field: the field stays on one side of the curve. -/
theorem not_outward_inward :
    ¬ IsRegularlyHomotopic (fun t : ℝ => exp (t * I)) (fun t => exp (t * I))
      (fun t => exp (t * I)) fun t => -exp (t * I) := by
  rintro ⟨Γ, W, h, ⟨hΓ0, hW0⟩, hΓ1, hW1⟩
  let f : ℝ → ℝ := fun s => (conj (deriv (Γ s) 0) * W s 0).im
  have hd : ∀ s, deriv (Γ s) 0 = fderiv ℝ (fun p : ℝ × ℝ => Γ p.1 p.2) (s, 0) (0, 1) := fun s => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => Γ p.1 p.2) _ (s, 0) :=
      (h.contDiff_curve.differentiable (by simp) _).hasFDerivAt
    have h2 : HasDerivAt (fun t : ℝ => (s, t)) ((0, 1) : ℝ × ℝ) 0 :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    exact (h1.comp_hasDerivAt (0 : ℝ) h2).deriv
  have hf : Continuous f := by
    have h1 : Continuous fun s => deriv (Γ s) 0 := by
      simp only [hd]
      exact ((h.contDiff_curve.continuous_fderiv (by simp)).comp
        (continuous_id.prodMk continuous_const)).clm_apply continuous_const
    have h2 : Continuous fun s => W s 0 :=
      h.contDiff_field.continuous.comp (continuous_id.prodMk continuous_const)
    exact continuous_im.comp ((continuous_conj.comp h1).mul h2)
  have hv : deriv (fun t : ℝ => exp (t * I)) 0 = I := by simp [deriv_circle]
  have h0 : f 0 = -1 := by simp [f, hΓ0, hW0, hv]
  have h1 : f 1 = 1 := by simp [f, hΓ1, hW1, hv]
  obtain ⟨s, -, hs⟩ := intermediate_value_Icc zero_le_one hf.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (f 0) (f 1) by rw [h0, h1]; norm_num)
  have hli := h.linearIndependent s 0
  have hne : deriv (Γ s) 0 ≠ 0 := by simpa using hli.ne_zero 0
  have := (LinearIndependent.pair_iff.1 hli (conj (deriv (Γ s) 0) * W s 0).re
    (-normSq (deriv (Γ s) 0)) ?_).2
  · exact hne (normSq_eq_zero.1 (neg_eq_zero.1 this))
  · have h2 : ((conj (deriv (Γ s) 0) * W s 0).re : ℂ) = conj (deriv (Γ s) 0) * W s 0 :=
      Complex.ext rfl (by simpa [f] using hs.symm)
    rw [real_smul, real_smul, h2, ofReal_neg, normSq_eq_conj_mul_self]
    ring

end Plane

end Published3.FramedRegularHomotopySanity
