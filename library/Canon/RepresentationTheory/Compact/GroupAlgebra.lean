import Canon.RepresentationTheory.Compact.PeterWeyl
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral


noncomputable section

namespace ContinuousMap

open MeasureTheory Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]


theorem groupConvolution_apply (μ : Measure G) [IsFiniteMeasure μ] (f₁ f₂ : C(G, ℂ)) (x : G) :
    groupConvolution μ f₁ f₂ x = ∫ g, f₁ (x * g⁻¹) * f₂ g ∂μ :=
  rfl

theorem integrable_of_continuous_of_compactSpace {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ν : Measure X)
    [IsFiniteMeasure ν] {φ : X → ℂ} (hφ : Continuous φ) : Integrable φ ν :=
  hφ.integrable_of_hasCompactSupport (isClosed_tsupport φ).isCompact

theorem isMulRightInvariant_of_isHaarMeasure (μ : Measure G) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hcont : Continuous (MulAut.conj g⁻¹ : G →* G) :=
    show Continuous fun y : G => g⁻¹ * y * g⁻¹⁻¹ by fun_prop
  have hconj : MeasurePreserving (MulAut.conj g⁻¹ : G →* G) μ μ :=
    MonoidHom.measurePreserving hcont
      (fun y => ⟨g * y * g⁻¹, by simp [mul_assoc]⟩) rfl
  have hfun : (fun x : G => x * g) = (fun x => g * x) ∘ (MulAut.conj g⁻¹ : G →* G) := by
    funext x
    simp [mul_assoc]
  rw [hfun, ← map_map (measurable_const_mul g) hconj.measurable, hconj.map_eq,
    map_mul_left_eq_self]

theorem isInvInvariant_of_isHaarMeasure (μ : Measure G) [μ.IsHaarMeasure] :
    μ.IsInvInvariant := by
  have := isMulRightInvariant_of_isHaarMeasure μ
  refine ⟨?_⟩
  have hc := isMulInvariant_eq_smul_of_compactSpace μ.inv μ
  set c := haarScalarFactor μ.inv μ
  have huniv : μ.inv Set.univ = μ Set.univ := by
    change Measure.map Inv.inv μ Set.univ = _
    rw [map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ]
  have h1 : (c : ENNReal) * μ Set.univ = 1 * μ Set.univ := by
    rw [one_mul]
    conv_rhs => rw [← huniv, hc]
    simp
  have hc1 : c = 1 := by
    rw [ENNReal.mul_left_inj (IsOpen.measure_ne_zero μ isOpen_univ Set.univ_nonempty)
      (measure_ne_top _ _), ENNReal.coe_eq_one] at h1
    exact h1
  change μ.inv = μ
  rw [hc, hc1, one_smul]

theorem groupConvolution_add_left (μ : Measure G) [IsFiniteMeasure μ] (f₁ f₂ f₃ : C(G, ℂ)) :
    groupConvolution μ (f₁ + f₂) f₃ = groupConvolution μ f₁ f₃ + groupConvolution μ f₂ f₃ := by
  ext x
  simp only [groupConvolution_apply, ContinuousMap.add_apply, add_mul]
  exact integral_add (integrable_of_continuous_of_compactSpace μ (by fun_prop))
    (integrable_of_continuous_of_compactSpace μ (by fun_prop))

theorem groupConvolution_add_right (μ : Measure G) [IsFiniteMeasure μ] (f₁ f₂ f₃ : C(G, ℂ)) :
    groupConvolution μ f₁ (f₂ + f₃) = groupConvolution μ f₁ f₂ + groupConvolution μ f₁ f₃ := by
  ext x
  simp only [groupConvolution_apply, ContinuousMap.add_apply, mul_add]
  exact integral_add (integrable_of_continuous_of_compactSpace μ (by fun_prop))
    (integrable_of_continuous_of_compactSpace μ (by fun_prop))

theorem groupConvolution_smul_left (μ : Measure G) [IsFiniteMeasure μ] (c : ℂ)
    (f₁ f₂ : C(G, ℂ)) :
    groupConvolution μ (c • f₁) f₂ = c • groupConvolution μ f₁ f₂ := by
  ext x
  simp only [groupConvolution_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
  exact integral_const_mul c _

theorem groupConvolution_smul_right (μ : Measure G) [IsFiniteMeasure μ] (c : ℂ)
    (f₁ f₂ : C(G, ℂ)) :
    groupConvolution μ f₁ (c • f₂) = c • groupConvolution μ f₁ f₂ := by
  ext x
  simp only [groupConvolution_apply, ContinuousMap.smul_apply, smul_eq_mul]
  rw [← integral_const_mul]
  congr 1
  funext g
  ring

theorem groupConvolution_zero_left (μ : Measure G) [IsFiniteMeasure μ] (f : C(G, ℂ)) :
    groupConvolution μ 0 f = 0 := by
  ext x
  simp [groupConvolution_apply]

theorem groupConvolution_zero_right (μ : Measure G) [IsFiniteMeasure μ] (f : C(G, ℂ)) :
    groupConvolution μ f 0 = 0 := by
  ext x
  simp [groupConvolution_apply]

theorem integral_mul_inv_mul_eq_groupConvolution (μ : Measure G) [μ.IsHaarMeasure]
    (f₁ f₂ : C(G, ℂ)) (x : G) :
    ∫ g, f₁ g * f₂ (g⁻¹ * x) ∂μ = groupConvolution μ f₁ f₂ x := by
  have := isInvInvariant_of_isHaarMeasure μ
  rw [groupConvolution_apply, ← integral_div_left_eq_self (fun g => f₁ g * f₂ (g⁻¹ * x)) μ x]
  congr 1
  funext g
  simp [div_eq_mul_inv, mul_assoc]

theorem groupConvolution_assoc [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure]
    (f₁ f₂ f₃ : C(G, ℂ)) :
    groupConvolution μ (groupConvolution μ f₁ f₂) f₃ =
      groupConvolution μ f₁ (groupConvolution μ f₂ f₃) := by
  have := isMulRightInvariant_of_isHaarMeasure μ
  ext x
  simp only [groupConvolution_apply]
  simp_rw [← integral_mul_const, ← integral_const_mul]
  have hc : Continuous (Function.uncurry fun k h : G => f₁ (x * k⁻¹) * (f₂ (k * h⁻¹) * f₃ h)) :=
    show Continuous fun p : G × G => f₁ (x * p.1⁻¹) * (f₂ (p.1 * p.2⁻¹) * f₃ p.2) by fun_prop
  conv_rhs => rw [integral_integral_swap (integrable_of_continuous_of_compactSpace _ hc)]
  congr 1
  funext h
  conv_rhs => rw [← integral_mul_right_eq_self _ h]
  congr 1
  funext g
  simp only [mul_inv_rev, mul_assoc, mul_inv_cancel, mul_one]

theorem norm_groupConvolution_le (μ : Measure G) [IsFiniteMeasure μ] (f₁ f₂ : C(G, ℂ)) :
    ‖groupConvolution μ f₁ f₂‖ ≤ μ.real Set.univ * ‖f₁‖ * ‖f₂‖ := by
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
  rw [groupConvolution_apply]
  refine (norm_integral_le_of_norm_le_const (C := ‖f₁‖ * ‖f₂‖)
    (Filter.Eventually.of_forall fun g => ?_)).trans (le_of_eq (by ring))
  rw [norm_mul]
  exact mul_le_mul (f₁.norm_coe_le_norm _) (f₂.norm_coe_le_norm _) (norm_nonneg _)
    (norm_nonneg _)


/-- Convolution is jointly continuous for the topology of uniform convergence. -/
theorem continuous_groupConvolution (μ : Measure G) [IsFiniteMeasure μ] :
    Continuous fun p : C(G, ℂ) × C(G, ℂ) => groupConvolution μ p.1 p.2 :=
  (LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun f₁ f₂ : C(G, ℂ) => groupConvolution μ f₁ f₂)
      (fun f₁ f₂ f₃ => groupConvolution_add_left μ f₁ f₂ f₃)
      (fun c f₁ f₂ => groupConvolution_smul_left μ c f₁ f₂)
      (fun f₁ f₂ f₃ => groupConvolution_add_right μ f₁ f₂ f₃)
      (fun c f₁ f₂ => groupConvolution_smul_right μ c f₁ f₂))
    (μ.real Set.univ) (fun f₁ f₂ => norm_groupConvolution_le μ f₁ f₂)).continuous₂

end ContinuousMap
