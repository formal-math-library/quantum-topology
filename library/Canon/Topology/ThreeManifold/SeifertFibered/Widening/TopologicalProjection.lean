import Canon.Topology.ThreeManifold.SeifertFibered
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt


open Set Topology Filter

namespace SeifertFibration

noncomputable def ofHomeomorphFst (h : ℂ ≃ₜ ℂ) : SeifertFibration (ℂ × Circle) ℂ where
  proj := ⟨fun x => h x.1, h.continuous.comp continuous_fst⟩
  surjective := fun w => ⟨(h.symm w, 1), h.apply_symm_apply w⟩
  multiplicity := fun _ => 1
  finite_singular := by simp
  exists_localModel := fun b => ⟨univ, isOpen_univ, mem_univ b, 0,
    by rw [Nat.cast_one]; exact isCoprime_one_right,
    ((Homeomorph.setCongr preimage_univ).trans (Homeomorph.Set.univ _)).trans
      ((Homeomorph.subRight (h.symm b)).prodCongr (Homeomorph.refl _)),
    ((Homeomorph.Set.univ ℂ).trans h.symm).trans (Homeomorph.subRight (h.symm b)), by simp,
    fun x => by simp [SeifertFibration.localModel]; rfl⟩

theorem norm_inv_sqrt_norm_mul (w : ℂ) :
    ‖((Real.sqrt ‖w‖ : ℂ))⁻¹ * w‖ = Real.sqrt ‖w‖ := by
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  by_cases hw : w = 0
  · simp [hw]
  · have hs : Real.sqrt ‖w‖ ≠ 0 := by
      rw [Real.sqrt_ne_zero (norm_nonneg w)]
      exact norm_ne_zero_iff.2 hw
    rw [inv_mul_eq_iff_eq_mul₀ hs]
    exact (Real.mul_self_sqrt (norm_nonneg w)).symm

noncomputable def normMulSelf : ℂ ≃ₜ ℂ where
  toFun z := (‖z‖ : ℂ) * z
  invFun w := ((Real.sqrt ‖w‖ : ℂ))⁻¹ * w
  left_inv z := by
    show ((Real.sqrt ‖(‖z‖ : ℂ) * z‖ : ℂ))⁻¹ * ((‖z‖ : ℂ) * z) = z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      Real.sqrt_mul_self (norm_nonneg z)]
    by_cases hz : z = 0
    · simp [hz]
    · exact inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz)) z
  right_inv w := by
    show (‖((Real.sqrt ‖w‖ : ℂ))⁻¹ * w‖ : ℂ) * (((Real.sqrt ‖w‖ : ℂ))⁻¹ * w) = w
    rw [norm_inv_sqrt_norm_mul]
    by_cases hw : w = 0
    · simp [hw]
    · have hs : Real.sqrt ‖w‖ ≠ 0 := by
        rw [Real.sqrt_ne_zero (norm_nonneg w)]
        exact norm_ne_zero_iff.2 hw
      exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hs) w
  continuous_toFun := (Complex.continuous_ofReal.comp continuous_norm).mul continuous_id
  continuous_invFun := by
    rw [continuous_iff_continuousAt]
    intro w
    by_cases hw : w = 0
    · subst hw
      show Tendsto (fun w : ℂ => ((Real.sqrt ‖w‖ : ℂ))⁻¹ * w) (𝓝 0)
        (𝓝 (((Real.sqrt ‖(0 : ℂ)‖ : ℂ))⁻¹ * 0))
      rw [mul_zero, tendsto_zero_iff_norm_tendsto_zero]
      simp_rw [norm_inv_sqrt_norm_mul]
      have h := (Real.continuous_sqrt.comp continuous_norm).tendsto (0 : ℂ)
      simpa [Function.comp_def] using h
    · have hs : (Real.sqrt ‖w‖ : ℂ) ≠ 0 := by
        rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero (norm_nonneg w)]
        exact norm_ne_zero_iff.2 hw
      exact ((Complex.continuous_ofReal.comp
        (Real.continuous_sqrt.comp continuous_norm)).continuousAt.inv₀ hs).mul continuousAt_id

theorem hasFDerivAt_normMulSelf :
    HasFDerivAt (normMulSelf : ℂ → ℂ) (0 : ℂ →L[ℝ] ℂ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hc] with t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  show ‖(‖0 + t‖ : ℂ) * (0 + t) - (‖(0 : ℂ)‖ : ℂ) * 0 - 0‖ ≤ c * ‖t‖
  rw [zero_add, mul_zero, sub_zero, sub_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg t)]
  exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg t)

noncomputable def notSubmersionFibration : SeifertFibration (ℂ × Circle) ℂ :=
  ofHomeomorphFst normMulSelf

theorem fderiv_notSubmersionFibration :
    fderiv ℝ (fun v : ℂ × ℝ => notSubmersionFibration.proj (v.1, Circle.exp v.2)) 0 = 0 := by
  have hf : HasFDerivAt (Prod.fst : ℂ × ℝ → ℂ) (ContinuousLinearMap.fst ℝ ℂ ℝ) 0 :=
    hasFDerivAt_fst
  have hg : HasFDerivAt (normMulSelf : ℂ → ℂ) (0 : ℂ →L[ℝ] ℂ) (Prod.fst (0 : ℂ × ℝ)) :=
    hasFDerivAt_normMulSelf
  have h : HasFDerivAt (fun v : ℂ × ℝ => notSubmersionFibration.proj (v.1, Circle.exp v.2))
      ((0 : ℂ →L[ℝ] ℂ).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) 0 :=
    hg.comp (0 : ℂ × ℝ) hf
  rw [h.fderiv, ContinuousLinearMap.zero_comp]

theorem not_surjective_fderiv_notSubmersionFibration :
    ¬ Function.Surjective
      (fderiv ℝ (fun v : ℂ × ℝ => notSubmersionFibration.proj (v.1, Circle.exp v.2)) 0) := by
  rw [fderiv_notSubmersionFibration]
  intro h
  obtain ⟨v, hv⟩ := h 1
  exact one_ne_zero hv.symm

theorem surjective_fderiv_ofHomeomorphFst_refl :
    Function.Surjective (fderiv ℝ (fun v : ℂ × ℝ =>
      (ofHomeomorphFst (Homeomorph.refl ℂ)).proj (v.1, Circle.exp v.2)) 0) := by
  have h : HasFDerivAt (fun v : ℂ × ℝ =>
      (ofHomeomorphFst (Homeomorph.refl ℂ)).proj (v.1, Circle.exp v.2))
      (ContinuousLinearMap.fst ℝ ℂ ℝ) 0 := hasFDerivAt_fst
  rw [h.fderiv]
  intro z
  exact ⟨(z, 0), rfl⟩

end SeifertFibration
