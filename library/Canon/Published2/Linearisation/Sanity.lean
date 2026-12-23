import Canon.Published2.Linearisation
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for the isotopy from a diffeomorphism to its derivative
-/

namespace Published2.LinearisationTests

open Linearisation

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : F → G}

/-- The family of `x ↦ x + x ^ 2` on the line is `x ↦ x + t * x ^ 2`. -/
theorem family_quadratic (t x : ℝ) : family (fun x : ℝ => x + x ^ 2) t x = x + t * x ^ 2 := by
  unfold family
  split_ifs with h
  · have h1 : HasDerivAt (fun x : ℝ => x + x ^ 2) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).fun_add (hasDerivAt_pow 2 (0 : ℝ))
    rw [h1.hasFDerivAt.fderiv, h]
    simp
  · simp only [smul_eq_mul]
    field_simp

/-- The family of a continuous linear map is constant. -/
theorem family_linear (L : E →L[ℝ] F) (t : ℝ) : family L t = L := by
  ext x
  unfold family
  split_ifs with h
  · rw [L.fderiv]
  · rw [map_smul, inv_smul_smul₀ h]

/-- At the time `1` the family is the map itself. -/
theorem family_one : family f 1 = f := by
  ext x
  simp [family]

/-- **The family respects composition.**  So every stage of the family of a diffeomorphism that
fixes the origin is a bijection, and its inverse is the stage of the family of the inverse. -/
theorem family_comp (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (h0 : f 0 = 0)
    (t : ℝ) : family (g ∘ f) t = family g t ∘ family f t := by
  ext x
  simp only [family, Function.comp_apply]
  split_ifs with h
  · rw [← h0] at hg
    rw [fderiv_comp _ hg hf, h0]
    rfl
  · rw [smul_inv_smul₀ h]

/-- **The integral formula**: the value of the family at `x` is the mean of the derivatives at the
points between the origin and `t • x`, applied to `x`. -/
theorem family_eq_integral [CompleteSpace F] (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0) (t : ℝ) (x : E) :
    family f t x = ∫ s in (0 : ℝ)..1, fderiv ℝ f ((s * t) • x) x := by
  unfold family
  split_ifs with h
  · simp [h]
  · have hc : Continuous fun s : ℝ => fderiv ℝ f ((s * t) • x) x :=
      ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => t⁻¹ • f ((s * t) • x))
        (fderiv ℝ f ((s * t) • x) x) s := by
      intro s
      have h1 : HasDerivAt (fun s : ℝ => (s * t) • x) (t • x) s := by
        simpa using ((hasDerivAt_id' s).mul_const t).smul_const x
      have h2 := HasDerivAt.fun_const_smul t⁻¹
        ((hf.differentiable one_ne_zero ((s * t) • x)).hasFDerivAt.comp_hasDerivAt s h1)
      rwa [map_smul, inv_smul_smul₀ h] at h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s)
      (hc.intervalIntegrable 0 1)]
    simp [h0]

/-- **The family is an isotopy**: its value depends continuously on the time and the point
together. -/
theorem continuous_family [CompleteSpace F] (hf : ContDiff ℝ 1 f) (h0 : f 0 = 0) :
    Continuous fun p : ℝ × E => family f p.1 p.2 := by
  simp only [family_eq_integral hf h0]
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
  exact ((hf.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply (by fun_prop)

end Published2.LinearisationTests
