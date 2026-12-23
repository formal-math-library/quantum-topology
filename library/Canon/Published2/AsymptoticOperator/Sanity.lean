/-
Tests for asymptotic operators.
-/
import Canon.Published2.AsymptoticOperator
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Tests for asymptotic operators

Without a term of order zero the asymptotic operator is nondegenerate exactly when the two boundary
conditions meet in zero alone.  With the term `i diag a` and real boundary values it is so exactly
when no `a k` is a multiple of `π`.  Its eigenvectors give the exponential solutions on the strip.
-/

namespace Published2.AsymptoticOperator.Sanity

open Set Complex

open scoped Real

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The value on a constant path, at the end `s = 0` of the interval. -/
theorem asymptoticOperator_const :
    asymptoticOperator (fun _ => I • ContinuousLinearMap.id ℝ ℂ)
      (fun _ => ContinuousLinearMap.id ℝ ℂ) (fun _ => 1) 0 = I := by
  simp [asymptoticOperator]

/-- **Exponential solutions.**  An eigenvector `η` of the asymptotic operator for the eigenvalue `l`
gives the solution `e^{l t} η(s)` of the equation on the strip. -/
theorem eq_zero_of_eigenvector {J B : ℝ → V →L[ℝ] V} {η : ℝ → V} {l s : ℝ} (t : ℝ)
    (hJ : ∀ v, J s (J s v) = -v) (h : asymptoticOperator J B η s = l • η s) :
    derivWithin (fun r => Real.exp (l * t) • η r) (Icc 0 1) s +
        J s (deriv (fun r => Real.exp (l * r) • η s) t) + B s (Real.exp (l * t) • η s) = 0 := by
  have h1 : deriv (fun r : ℝ => Real.exp (l * r) • η s) t = Real.exp (l * t) • l • η s := by
    have h2 : HasDerivAt (fun r : ℝ => Real.exp (l * r)) (Real.exp (l * t) * l) t := by
      simpa using ((hasDerivAt_id t).const_mul l).exp
    rw [(h2.smul_const (η s)).deriv, mul_smul]
  have h3 : derivWithin (fun r => Real.exp (l * t) • η r) (Icc 0 1) s =
      Real.exp (l * t) • derivWithin η (Icc 0 1) s := derivWithin_fun_const_smul_field _ _
  have h4 : J s (l • η s) = -(derivWithin η (Icc 0 1) s + B s (η s)) := by
    rw [← h, asymptoticOperator, hJ]
  rw [h1, h3, map_smul, h4, map_smul]
  simp only [smul_neg, smul_add]
  abel

/-- **Transverse boundary conditions.**  Without a term of order zero the asymptotic operator is
nondegenerate exactly when the two boundary conditions meet in zero alone. -/
theorem isNondegenerate_zero_iff {J : ℝ → V →L[ℝ] V} (hJ : ∀ s v, J s (J s v) = -v)
    (F₀ F₁ : Submodule ℝ V) :
    IsNondegenerate J (fun _ => 0) F₀ F₁ ↔ F₀ ⊓ F₁ = ⊥ := by
  have hinj : ∀ s v, J s v = 0 → v = 0 := fun s v h => by
    simpa [h] using (hJ s v).symm
  rw [Submodule.eq_bot_iff]
  constructor
  · intro h v hv
    refine h (fun _ => v) contDiffOn_const hv.1 hv.2 (fun s hs => ?_) 0 (left_mem_Icc.2 zero_le_one)
    simp [asymptoticOperator]
  · intro h ξ hξ h0 h1 hA s hs
    have hc : ∀ x ∈ Icc (0 : ℝ) 1, ξ x = ξ 0 :=
      constant_of_derivWithin_zero (hξ.differentiableOn one_ne_zero) fun x hx => by
        simpa [asymptoticOperator] using hinj x _ (hA x (Ico_subset_Icc_self hx))
    rw [hc s hs]
    exact h _ ⟨h0, hc 1 (right_mem_Icc.2 zero_le_one) ▸ h1⟩

/-- **Two lines in the plane.**  For the real and the imaginary line, which are transverse, the
asymptotic operator without a term of order zero is nondegenerate. -/
theorem isNondegenerate_lines :
    IsNondegenerate (fun _ => I • ContinuousLinearMap.id ℝ ℂ) (fun _ => 0)
      (Submodule.span ℝ {1}) (Submodule.span ℝ {I}) := by
  refine (isNondegenerate_zero_iff (fun s v => by simp [← mul_assoc]) _ _).2 ?_
  rw [Submodule.eq_bot_iff]
  rintro v ⟨h0, h1⟩
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h0
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 h1
  have := congrArg re hb
  simp at this
  simp [← this]

/-- The vectors of `ℂ^d` with real entries. -/
def realSubspace (d : ℕ) : Submodule ℝ (Fin d → ℂ) where
  carrier := {v | ∀ k, (v k).im = 0}
  zero_mem' := by simp
  add_mem' hv hw k := by simp [hv k, hw k]
  smul_mem' c v hv k := by simp [hv k]

/-- The endomorphism `i diag a` of `ℂ^d`. -/
noncomputable def diagI {d : ℕ} (a : Fin d → ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  ContinuousLinearMap.pi fun k => (a k * I) • ContinuousLinearMap.proj k

/-- **Diagonal terms.**  With real boundary values and the term `i diag a` of order zero the
asymptotic operator is nondegenerate exactly when no `a k` is a multiple of `π`. -/
theorem isNondegenerate_diag_iff {d : ℕ} (a : Fin d → ℝ) :
    IsNondegenerate (fun _ => I • ContinuousLinearMap.id ℝ (Fin d → ℂ)) (fun _ => diagI a)
        (realSubspace d) (realSubspace d) ↔ ∀ (k : Fin d) (n : ℤ), a k ≠ n * π := by
  constructor
  · intro h k n hk
    have hd : ∀ s : ℝ, HasDerivAt
        (fun (s : ℝ) (j : Fin d) => if j = k then cexp (-(a k * I) * s) else 0)
        (fun j => if j = k then cexp (-(a k * I) * s) * -(a k * I) else 0) s := fun s => by
      refine hasDerivAt_pi.2 fun j => ?_
      by_cases hj : j = k
      · simpa [hj] using ((hasDerivAt_id (s : ℂ)).const_mul (-(a k * I))).cexp.comp_ofReal
      · simpa [hj] using hasDerivAt_const s (0 : ℂ)
    have h1 := congrFun (h (fun (s : ℝ) (j : Fin d) => if j = k then cexp (-(a k * I) * s) else 0)
      ?_ (fun j => ?_) (fun j => ?_) (fun s hs => ?_) 0 (left_mem_Icc.2 zero_le_one)) k
    · simp at h1
    · refine (contDiff_pi.2 fun j => ?_).contDiffOn
      by_cases hj : j = k
      · simp only [hj, if_true]
        exact (contDiff_const.mul ofRealCLM.contDiff).cexp
      · simpa [hj] using contDiff_const
    · by_cases hj : j = k <;> simp [hj]
    · by_cases hj : j = k <;> simp [hj, exp_im, hk]
    · rw [asymptoticOperator, (hd s).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc zero_lt_one s hs)]
      ext j
      by_cases hj : j = k <;> simp [hj, diagI]
      ring
  · intro h ξ hξ h0 h1 hA s hs
    ext k
    have hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => ξ s k) (-(a k * I) * ξ s k)
        (Icc 0 1) s := fun s hs => by
      have h2 := hasDerivWithinAt_pi.1 ((hξ.differentiableOn one_ne_zero) s hs).hasDerivWithinAt k
      have h3 := congrFun (hA s hs) k
      have h4 : derivWithin ξ (Icc 0 1) s k + a k * I * ξ s k = 0 := by
        simpa [asymptoticOperator, diagI] using h3
      rwa [eq_neg_of_add_eq_zero_left h4, ← neg_mul] at h2
    have hg : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s : ℝ => cexp (a k * I * s) * ξ s k) 0
        (Icc 0 1) s := fun s hs => by
      have h2 := ((hasDerivAt_id (s : ℂ)).const_mul (a k * I)).cexp.comp_ofReal
      have h3 := h2.hasDerivWithinAt.mul (hd s hs)
      refine h3.congr_deriv ?_
      simp
      ring
    have hc := constant_of_derivWithin_zero (fun s hs => (hg s hs).differentiableWithinAt)
      fun s hs => (hg s (Ico_subset_Icc_self hs)).derivWithin
        (uniqueDiffOn_Icc zero_lt_one s (Ico_subset_Icc_self hs))
    have hk : ξ 0 k = 0 := by
      have h2 : cexp (a k * I) * ξ 1 k = ξ 0 k := by
        simpa using hc 1 (right_mem_Icc.2 zero_le_one)
      have h3 := congrArg im h2
      rw [mul_im, h0 k, h1 k, mul_zero, zero_add, mul_eq_zero] at h3
      have h4 : (cexp (a k * I)).im ≠ 0 := by
        rw [exp_ofReal_mul_I_im, Ne, Real.sin_eq_zero_iff]
        rintro ⟨n, hn⟩
        exact h k n hn.symm
      have h5 : ξ 1 k = 0 := Complex.ext (h3.resolve_left h4) (h1 k)
      rw [← h2, h5, mul_zero]
    have h2 := hc s hs
    simpa [hk] using h2

end Published2.AsymptoticOperator.Sanity
