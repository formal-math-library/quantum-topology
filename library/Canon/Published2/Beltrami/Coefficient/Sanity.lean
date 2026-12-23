/-
Tests of the Beltrami coefficient of a map of the plane.
-/
import Canon.Analysis.Complex.BeltramiEquation
import Canon.Published2.Beltrami.Coefficient
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Complex.Conformal

namespace Published2.Beltrami.Coefficient.Sanity

open MeasureTheory
open scoped ComplexConjugate ContDiff

/-! ## Values -/

/-- If `f (z + w) = f z + a w + b w̄ + o(w)`, then the coefficient of `f` at `z` is `b / a`. -/
theorem coefficient_of_hasFDerivAt {f : ℂ → ℂ} {z a b : ℂ}
    (h : HasFDerivAt f (a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z) :
    coefficient f z = b / a := by
  rw [coefficient, h.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I, mul_one]
  congr 1
  · linear_combination ((b * (-1) + a) / 2) * Complex.I_mul_I
  · linear_combination (-(b * (-1) + a) / 2) * Complex.I_mul_I

/-- Every real linear map of the plane is `w ↦ a w + b w̄` for some `a` and `b`. -/
private theorem exists_eq (L : ℂ →L[ℝ] ℂ) :
    L = ((L 1 - Complex.I * L Complex.I) / 2) • ContinuousLinearMap.id ℝ ℂ +
      ((L 1 + Complex.I * L Complex.I) / 2) • (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  refine ContinuousLinearMap.coe_injective (Complex.basisOneI.ext fun i => ?_)
  fin_cases i
  · simp
    ring
  · simp
    linear_combination L Complex.I * Complex.I_mul_I

/-- The affine map `w ↦ a w + b w̄ + c` has the coefficient `b / a` everywhere. -/
theorem coefficient_affine (a b c z : ℂ) :
    coefficient (fun w => a * w + b * conj w + c) z = b / a := by
  refine coefficient_of_hasFDerivAt ?_
  have h := (((a • ContinuousLinearMap.id ℝ ℂ + b • (Complex.conjCLE : ℂ →L[ℝ] ℂ)).hasFDerivAt
    (x := z)).add_const c)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
  simp

/-- The map `w ↦ w + w̄² / 2`, which preserves the orientation of the open unit disc, has the
coefficient `z̄` at `z`. -/
theorem coefficient_quadratic (z : ℂ) :
    coefficient (fun w => w + conj w ^ 2 / 2) z = conj z := by
  have h : HasFDerivAt (fun w : ℂ => w + conj w ^ 2 / 2)
      ((1 : ℂ) • ContinuousLinearMap.id ℝ ℂ + conj z • (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    have h₁ : HasFDerivAt (fun w : ℂ => conj w) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt
    have h₂ := ((hasFDerivAt_id (𝕜 := ℝ) z).add ((h₁.pow 2).mul_const (2 : ℂ)⁻¹))
    refine (h₂.congr_fderiv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => ?_)
    · ext w
      simp
      ring
    · simp [div_eq_mul_inv]
  simpa using coefficient_of_hasFDerivAt h

/-- Complex conjugation, for which `f_z = 0`, has the coefficient `0` by convention. -/
theorem coefficient_conj (z : ℂ) : coefficient (fun w => conj w) z = 0 := by
  simpa using coefficient_affine 0 1 0 z

/-! ## Conformal maps and complex structures -/

private theorem det_eq (L : ℂ →L[ℝ] ℂ) :
    L.det = ‖(L 1 - Complex.I * L Complex.I) / 2‖ ^ 2 -
      ‖(L 1 + Complex.I * L Complex.I) / 2‖ ^ 2 := by
  have h : L.det = (L 1).re * (L Complex.I).im - (L Complex.I).re * (L 1).im := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply]
  rw [h, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.normSq_apply]
  simp
  ring

/-- A map that preserves the orientation at `z` has a coefficient of absolute value less than `1`
there. -/
theorem norm_coefficient_lt_one {f : ℂ → ℂ} {z : ℂ} (h : 0 < (fderiv ℝ f z).det) :
    ‖coefficient f z‖ < 1 := by
  rw [det_eq, sub_pos] at h
  have h' := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
  rw [coefficient, norm_div]
  exact (div_lt_one ((norm_nonneg _).trans_lt h')).2 h'

/-- A map that reverses the orientation at `z` with `f_z ≠ 0` has a coefficient of absolute value
greater than `1` there. -/
theorem one_lt_norm_coefficient {f : ℂ → ℂ} {z : ℂ} (h : (fderiv ℝ f z).det < 0)
    (h₀ : fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I ≠ 0) :
    1 < ‖coefficient f z‖ := by
  rw [det_eq, sub_neg] at h
  have h' := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
  rw [coefficient, norm_div]
  exact (one_lt_div (norm_pos_iff.2 (div_ne_zero h₀ two_ne_zero))).2 h'

/-- Two maps that preserve the orientation at `z` pull the standard complex structure back to the
same complex structure at `z` exactly if their coefficients at `z` agree: their differentials then
differ by multiplication with a complex number. -/
theorem coefficient_eq_iff {f g : ℂ → ℂ} {z : ℂ} (hf : 0 < (fderiv ℝ f z).det)
    (hg : 0 < (fderiv ℝ g z).det) :
    coefficient f z = coefficient g z ↔
      ∃ c : ℂ, ∀ w : ℂ, fderiv ℝ f z w = c * fderiv ℝ g z w := by
  have ne_zero : ∀ L : ℂ →L[ℝ] ℂ, 0 < L.det → (L 1 - Complex.I * L Complex.I) / 2 ≠ 0 := by
    intro L hL h
    rw [det_eq, h, norm_zero] at hL
    nlinarith [sq_nonneg ‖(L 1 + Complex.I * L Complex.I) / 2‖]
  have hf' := ne_zero _ hf
  have hg' := ne_zero _ hg
  constructor
  · intro h
    refine ⟨((fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2) /
      ((fderiv ℝ g z 1 - Complex.I * fderiv ℝ g z Complex.I) / 2), fun w => ?_⟩
    have hfw := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (exists_eq (fderiv ℝ f z))
    have hgw := congrArg (fun L : ℂ →L[ℝ] ℂ => L w) (exists_eq (fderiv ℝ g z))
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] at hfw hgw
    rw [coefficient, coefficient, div_eq_div_iff hf' hg'] at h
    rw [hfw, hgw, eq_comm, div_mul_eq_mul_div, div_eq_iff hg']
    linear_combination -conj w * h
  · rintro ⟨c, hc⟩
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp [hc] at hf'
    rw [coefficient, coefficient, hc, hc, div_eq_div_iff ?_ hg']
    · ring
    · simpa [hc] using hf'

/-- A map that preserves the orientation at `z` is complex differentiable there exactly if its
coefficient vanishes. -/
theorem coefficient_eq_zero_iff {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z)
    (h : 0 < (fderiv ℝ f z).det) : coefficient f z = 0 ↔ DifferentiableAt ℂ f z := by
  have h₀ : (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I) / 2 ≠ 0 := by
    intro h'
    rw [det_eq, h', norm_zero] at h
    nlinarith [sq_nonneg ‖(fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I) / 2‖]
  rw [differentiableAt_complex_iff_differentiableAt_real, and_iff_right hf, coefficient,
    div_eq_zero_iff, or_iff_left h₀, smul_eq_mul]
  constructor
  · intro h'
    linear_combination -2 * Complex.I * h' + fderiv ℝ f z Complex.I * Complex.I_mul_I
  · intro h'
    linear_combination Complex.I / 2 * h' + fderiv ℝ f z 1 / 2 * Complex.I_mul_I

/-- A complex differentiable map with non-zero derivative, applied after `f`, does not change the
coefficient. -/
theorem coefficient_comp_left {f g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g (f z))
    (hg' : deriv g (f z) ≠ 0) (hf : DifferentiableAt ℝ f z) :
    coefficient (g ∘ f) z = coefficient f z := by
  have h : ∀ w, fderiv ℝ (g ∘ f) z w = deriv g (f z) * fderiv ℝ f z w := by
    intro w
    rw [fderiv_comp z (hg.restrictScalars ℝ) hf, hg.fderiv_restrictScalars ℝ]
    simp [mul_comm]
  have half : ∀ a : ℂ, deriv g (f z) * a / 2 = deriv g (f z) * (a / 2) := fun _ => mul_div_assoc ..
  rw [coefficient, coefficient, h, h, mul_left_comm, ← mul_add, ← mul_sub, half, half,
    mul_div_mul_left _ _ hg']

/-- When a complex differentiable map `g` is applied before `f`, the coefficient is multiplied by
the quotient of the conjugate of `g'` by `g'`. -/
theorem coefficient_comp_right {f g : ℂ → ℂ} {z : ℂ} (hg : DifferentiableAt ℂ g z)
    (hf : DifferentiableAt ℝ f (g z)) :
    coefficient (f ∘ g) z = coefficient f (g z) * (conj (deriv g z) / deriv g z) := by
  have h : HasFDerivAt (f ∘ g)
      (((fderiv ℝ f (g z) 1 - Complex.I * fderiv ℝ f (g z) Complex.I) / 2 * deriv g z) •
          ContinuousLinearMap.id ℝ ℂ +
        ((fderiv ℝ f (g z) 1 + Complex.I * fderiv ℝ f (g z) Complex.I) / 2 * conj (deriv g z)) •
          (Complex.conjCLE : ℂ →L[ℝ] ℂ)) z := by
    refine (hf.hasFDerivAt.comp z (hg.restrictScalars ℝ).hasFDerivAt).congr_fderiv ?_
    ext w
    have h' := congrArg (fun L : ℂ →L[ℝ] ℂ => L (deriv g z * w)) (exists_eq (fderiv ℝ f (g z)))
    simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul] at h'
    rw [hg.fderiv_restrictScalars ℝ]
    simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
      ContinuousLinearMap.coe_restrictScalars']
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm w, h']
    ring
  rw [coefficient_of_hasFDerivAt h, coefficient, div_mul_div_comm]

/-! ## The Beltrami equation -/

/-- A continuously differentiable function has its classical derivatives as distributional
derivatives. -/
private theorem hasDistribDeriv {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) (v : ℂ) :
    Complex.HasDistribDeriv v f fun z => fderiv ℝ f z v := by
  have hf' : Continuous fun z => fderiv ℝ f z v :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine ⟨hf.continuous.locallyIntegrable, hf'.locallyIntegrable, fun w hw hc => ?_⟩
  have hw' : Continuous fun z => fderiv ℝ w z v :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hc' : HasCompactSupport fun z => fderiv ℝ w z v := hc.fderiv_apply ℝ v
  have h := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (f := w) (g := f)
    (v := v) ((hw'.smul hf.continuous).integrable_of_hasCompactSupport hc'.smul_right)
    ((hw.continuous.smul hf').integrable_of_hasCompactSupport hc.smul_right)
    ((hw.continuous.smul hf.continuous).integrable_of_hasCompactSupport hc.smul_right)
    (fun z _ => hw.differentiable (by simp) z) fun z _ => hf.differentiable one_ne_zero z
  rw [h, neg_neg]

/-- A continuously differentiable map of the plane with `f_z ≠ 0` everywhere solves the Beltrami
equation with its own coefficient. -/
theorem isBeltramiSolution {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f)
    (h : ∀ z, fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I ≠ 0) :
    Complex.IsBeltramiSolution (coefficient f) f := by
  refine ⟨_, _, hasDistribDeriv hf 1, hasDistribDeriv hf Complex.I, fun K hK => ?_,
    Filter.Eventually.of_forall fun z => ?_⟩
  · have : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top⟩
    have memLp : ∀ v, MemLp (fun z => fderiv ℝ f z v) 2 (volume.restrict K) := fun v => by
      have hf' : Continuous fun z => fderiv ℝ f z v :=
        (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf'.continuousOn
      exact MemLp.of_bound hf'.aestronglyMeasurable C
        ((ae_restrict_iff' hK.measurableSet).2 (Filter.Eventually.of_forall hC))
    exact ⟨memLp 1, memLp Complex.I⟩
  · rw [coefficient, div_mul_cancel₀ _ (div_ne_zero (h z) two_ne_zero)]

end Published2.Beltrami.Coefficient.Sanity
