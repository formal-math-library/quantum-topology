import Canon.VolumeConjecture.HyperbolicKnots.Proofs.TwistKnots.Landscape
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The inner rate of the twist knots

The function `lob` is odd about `π / 2` and satisfies a duplication formula.  So the weights of the
sum of the twist knots, of rate `(lob (π/2 + π u) + 4 lob (π/4 - π u/2)) / (2 π)` at equal inner
colours, have the even rate `innerRate u`.

## Main results

* `KashaevVolumeConjecture.TwistKnots.lob_pi_sub`, `KashaevVolumeConjecture.TwistKnots.lob_two_mul`
* `KashaevVolumeConjecture.TwistKnots.innerRate_eq`: the rate of the weights.
-/

noncomputable section

open Complex Set
open WRT.FigureEightAsymptotics (lob lobDeriv hasDerivAt_lob lobDeriv_eq)
open scoped Real

namespace KashaevVolumeConjecture.TwistKnots

variable {u α : ℂ}

/-- The value at the right angle is zero. -/
theorem lob_pi_div_two : lob (π / 2) = 0 := by
  have : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [lob, show (π : ℂ) / 2 / π = 1 / 2 by field_simp]
  simp

/-- A vertical strip is open and convex. -/
theorem strip_isOpen_convex (a b : ℝ) :
    IsOpen {α : ℂ | a < α.re ∧ α.re < b} ∧ Convex ℝ {α : ℂ | a < α.re ∧ α.re < b} :=
  ⟨(isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_re continuous_const),
    (convex_halfSpace_re_gt a).inter (convex_halfSpace_re_lt b)⟩

/-- `lob` is odd about `π / 2`. -/
theorem lob_pi_sub (h₀ : 0 < α.re) (h₁ : α.re < π) : lob (π - α) = -lob α := by
  have hπ := Real.pi_pos
  obtain ⟨ho, hc⟩ := strip_isOpen_convex 0 π
  have hd : ∀ α ∈ {α : ℂ | 0 < α.re ∧ α.re < π},
      HasDerivAt (fun α => lob (π - α) + lob α) 0 α := fun α hα => by
    have h1 : 0 < (π - α : ℂ).re := by simpa using hα.2
    have h2 : (π - α : ℂ).re < π := by simpa using hα.1
    refine ((((hasDerivAt_lob h1 h2).comp α ((hasDerivAt_id α).const_sub (π : ℂ))).add
      (hasDerivAt_lob hα.1 hα.2)).congr_deriv ?_ :)
    rw [lobDeriv_eq h1 h2, lobDeriv_eq hα.1 hα.2, Complex.sin_pi_sub]
    ring
  have h := ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun α hα => (hd α hα).differentiableAt.differentiableWithinAt) (fun α hα => (hd α hα).deriv)
    (x := α) (y := π / 2) ⟨h₀, h₁⟩ (by simpa using hπ)
  simp only [show (π : ℂ) - π / 2 = π / 2 by ring, lob_pi_div_two, add_zero] at h
  linear_combination h

/-- The duplication formula. -/
theorem lob_two_mul (h₀ : 0 < α.re) (h₁ : α.re < π / 2) :
    lob (2 * α) = 2 * lob α - 2 * lob (π / 2 - α) := by
  have hπ := Real.pi_pos
  obtain ⟨ho, hc⟩ := strip_isOpen_convex 0 (π / 2)
  have hd : ∀ α ∈ {α : ℂ | 0 < α.re ∧ α.re < π / 2},
      HasDerivAt (fun α => lob (2 * α) - 2 * lob α + 2 * lob (π / 2 - α)) 0 α := fun α hα => by
    have h1 : 0 < (2 * α : ℂ).re := by simpa using hα.1
    have h2 : (2 * α : ℂ).re < π := by simp; linarith [hα.2]
    have h3 : 0 < (π / 2 - α : ℂ).re := by simpa using hα.2
    have h4 : (π / 2 - α : ℂ).re < π / 2 := by simpa using hα.1
    refine (((((hasDerivAt_lob h1 h2).comp α ((hasDerivAt_id α).const_mul (2 : ℂ))).sub
      ((hasDerivAt_lob hα.1 (by linarith [hα.2])).const_mul 2)).add
      (((hasDerivAt_lob h3 (by linarith)).comp α
        ((hasDerivAt_id α).const_sub (π / 2 : ℂ))).const_mul 2)).congr_deriv ?_ :)
    have hs := WRT.FigureEightAsymptotics.re_two_mul_sin_pos hα.1 (by linarith [hα.2])
    have hs' := WRT.FigureEightAsymptotics.re_two_mul_sin_pos h3 (by linarith)
    have hne : 2 * Complex.sin α ≠ 0 := fun h => by simp [h] at hs
    have hne' : 2 * Complex.sin (π / 2 - α) ≠ 0 := fun h => by simp [h] at hs'
    have a1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hs))
    have a2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hs'))
    have hlog : log (2 * Complex.sin (2 * α)) =
        log (2 * Complex.sin α) + log (2 * Complex.sin (π / 2 - α)) := by
      rw [← Complex.log_mul hne hne' ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩,
        Complex.sin_two_mul, Complex.sin_pi_div_two_sub]
      ring_nf
    rw [lobDeriv_eq h1 h2, lobDeriv_eq hα.1 (by linarith [hα.2]), lobDeriv_eq h3 (by linarith),
      hlog]
    ring
  have h := ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun α hα => (hd α hα).differentiableAt.differentiableWithinAt) (fun α hα => (hd α hα).deriv)
    (x := α) (y := π / 4) ⟨h₀, h₁⟩ (by simp; constructor <;> linarith)
  simp only [show (2 : ℂ) * (π / 4) = π / 2 by ring, show (π : ℂ) / 2 - π / 4 = π / 4 by ring,
    lob_pi_div_two] at h
  linear_combination h

/-- The inner rate is even. -/
theorem innerRate_neg (u : ℂ) : innerRate (-u) = innerRate u := by
  simp only [innerRate, mul_neg, neg_div, sub_neg_eq_add, ← sub_eq_add_neg]
  rw [add_comm]

/-- **The rate of the weights** at equal inner colours. -/
theorem innerRate_eq (hu : u.re ∈ Ioo (-(1 / 2) : ℝ) (1 / 2)) :
    (lob (π / 2 + π * u) + 4 * lob (π / 4 - π * u / 2)) / (2 * π) = innerRate u := by
  have hπ := Real.pi_pos
  have hπC : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hπ.ne'
  obtain ⟨-, h2⟩ := re_angle_mem hu
  have h3 := lob_two_mul h2.1 h2.2
  have h4 := lob_pi_sub (α := 2 * (π / 4 - π * u / 2)) (by simpa using h2.1)
    (by simpa using (by linarith [h2.2] : 2 * ((π : ℂ) / 4 - π * u / 2).re < π))
  rw [show (π : ℂ) - 2 * (π / 4 - π * u / 2) = π / 2 + π * u by ring] at h4
  rw [show (π : ℂ) / 2 - (π / 4 - π * u / 2) = π / 4 + π * u / 2 by ring] at h3
  rw [h4, h3, innerRate]
  field_simp
  ring

end KashaevVolumeConjecture.TwistKnots
