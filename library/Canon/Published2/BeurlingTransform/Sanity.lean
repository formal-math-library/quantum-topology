/-
Tests for the Fourier multiplier of the Beurling–Ahlfors transform.
-/
import Canon.Geometry.Manifold.RiemannSurface.CovariantDerivative
import Canon.Published2.BeurlingTransform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for the Fourier multiplier of the Beurling–Ahlfors transform

On the exponential functions the multiplier turns `∂̄` into `∂`.  It has absolute value one outside
zero, so that the transform is an isometry of the functions with mean value zero.
-/

namespace Published2.BeurlingTransform.Sanity

open Complex

/-- The function `exp (i (ξ x + η y))` of the complex variable `x + i y`. -/
noncomputable def wave (ξ η : ℝ) (z : ℂ) : ℂ :=
  exp (I * (ξ * z.re + η * z.im))

/-- Its derivatives along the two axes. -/
theorem hasFDerivAt_wave (ξ η : ℝ) (z : ℂ) : ∃ L : ℂ →L[ℝ] ℂ, HasFDerivAt (wave ξ η) L z ∧
    L 1 = I * ξ * wave ξ η z ∧ L I = I * η * wave ξ η z := by
  have h : HasFDerivAt (fun z : ℂ => I * (ξ * (z.re : ℂ) + η * (z.im : ℂ)))
      (I • ((ξ : ℂ) • (ofRealCLM.comp reCLM) + (η : ℂ) • (ofRealCLM.comp imCLM)) : ℂ →L[ℝ] ℂ) z :=
    ((((ofRealCLM.comp reCLM).hasFDerivAt (x := z)).const_mul (ξ : ℂ)).add
      (((ofRealCLM.comp imCLM).hasFDerivAt (x := z)).const_mul (η : ℂ))).const_mul I
  exact ⟨_, h.cexp, by simp [wave]; ring, by simp [wave]; ring⟩

/-- The multiplier turns the derivative `∂̄` of the function `exp (i (ξ x + η y))` into `∂`. -/
theorem multiplier_mul (ξ η : ℝ) (z : ℂ) :
    multiplier ξ η * wirtingerDerivConj (wave ξ η) z = wirtingerDeriv (wave ξ η) z := by
  obtain ⟨L, hL, h1, h2⟩ := hasFDerivAt_wave ξ η z
  rw [wirtingerDerivConj, wirtingerDeriv, hL.fderiv, h1, h2, multiplier]
  by_cases h0 : (ξ + I * η : ℂ) = 0
  · have h3 := congrArg re h0
    have h4 := congrArg im h0
    simp at h3 h4
    simp [h3, h4]
  · field_simp

/-- It has absolute value one at a frequency other than zero. -/
theorem norm_multiplier {ξ η : ℝ} (h : (ξ, η) ≠ 0) : ‖multiplier ξ η‖ = 1 := by
  have h1 : (ξ - I * η : ℂ) = starRingEnd ℂ (ξ + I * η) := by simp [sub_eq_add_neg]
  have h2 : (ξ + I * η : ℂ) ≠ 0 := fun h0 => h <| by
    have h3 := congrArg re h0
    have h4 := congrArg im h0
    simp at h3 h4
    simp [h3, h4]
  rw [multiplier, h1, norm_div, norm_conj, div_self (norm_ne_zero_iff.2 h2)]

/-- Some values. -/
theorem multiplier_values :
    multiplier 0 0 = 0 ∧ multiplier 3 0 = 1 ∧ multiplier 0 3 = -1 ∧ multiplier 1 1 = -I := by
  have h : (1 + I : ℂ) ≠ 0 := fun h => by simpa using congrArg re h
  refine ⟨by simp [multiplier], by simp [multiplier], ?_, ?_⟩
  · rw [multiplier]
    simp
  · rw [multiplier, ofReal_one, mul_one, div_eq_iff h]
    linear_combination I_sq

end Published2.BeurlingTransform.Sanity
