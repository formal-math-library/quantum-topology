/-
Convolutions of approximate units at the identity of a compact group.
-/
import Canon.Lemmas.SU2Rep.SU2
import Canon.Lemmas.WittenVolume.IrrepFamily
import Canon.SU2Rep.SymplecticVolume.Proofs.RegionIntegral.Coordinates

/-!
# Convolutions of approximate units

The convolution of two approximate units at the identity of a compact group is one, central when
they are; central functions on `SU(2)` are unchanged by inversion; and weights which shrink to the
identity evaluate continuous functions there uniformly in a parameter.

## Main definitions and statements

* `ConjectureProofs.SymplecticVolume.convUnit`: the convolution.
* `ConjectureProofs.SymplecticVolume.isApproxUnit_convUnit`: it is an approximate unit.
* `ConjectureProofs.SymplecticVolume.eventually_abs_sub_le`: uniform evaluation.
-/

open MeasureTheory Filter Topology WittenVolume Matrix
open scoped Pointwise

noncomputable section

namespace ConjectureProofs.SymplecticVolume

variable {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G)

/-- The convolution `m ↦ ∫ z, ψ z * φ (m * z⁻¹)` of two functions. -/
def convUnit (ψ φ : G → ℝ) (m : G) : ℝ := ∫ z, ψ z * φ (m * z⁻¹) ∂μ

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

omit [μ.IsHaarMeasure] in
/-- The convolution of continuous functions is continuous. -/
theorem continuous_convUnit {ψ φ : G → ℝ} (hψ : Continuous ψ) (hφ : Continuous φ) :
    Continuous (convUnit μ ψ φ) := by
  have h := continuous_parametric_integral_of_continuous (μ := μ)
    (f := fun m z => ψ z * φ (m * z⁻¹)) (by fun_prop) isCompact_univ
  simp only [Measure.restrict_univ] at h
  exact h

omit [IsProbabilityMeasure μ] in
/-- The convolution of central functions is central. -/
theorem convUnit_conj {ψ φ : G → ℝ} (hψc : Continuous ψ) (hφc : Continuous φ)
    (hψ : ∀ k z, ψ (k * z * k⁻¹) = ψ z) (hφ : ∀ k z, φ (k * z * k⁻¹) = φ z) (k m : G) :
    convUnit μ ψ φ (k * m * k⁻¹) = convUnit μ ψ φ m := by
  have hk := measurePreserving_translate μ k k⁻¹ true
  simp only [cond_true] at hk
  simp only [convUnit]
  conv_lhs => rw [← hk.map_eq]
  rw [integral_map hk.measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (.of_forall fun z => ?_)
  simp only
  rw [hψ, show k * m * k⁻¹ * (k * z * k⁻¹)⁻¹ = k * (m * z⁻¹) * k⁻¹ by group, hφ]

/-- **The convolution of approximate units** is an approximate unit. -/
theorem isApproxUnit_convUnit {ι : Type*} {l : Filter ι} {ψ φ : ι → G → ℝ}
    (hψ : IsApproxUnit l μ ψ) (hφ : IsApproxUnit l μ φ) :
    IsApproxUnit l μ fun n => convUnit μ (ψ n) (φ n) where
  continuous n := continuous_convUnit μ (hψ.continuous n) (hφ.continuous n)
  nonneg n m := integral_nonneg fun z => mul_nonneg (hψ.nonneg n z) (hφ.nonneg n _)
  integral_eq_one n := by
    have : μ.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μ
    have hc : Continuous fun p : G × G => ψ n p.2 * φ n (p.1 * p.2⁻¹) :=
      ((hψ.continuous n).comp continuous_snd).mul ((hφ.continuous n).comp (by fun_prop))
    simp only [convUnit]
    rw [integral_integral_swap (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp only [integral_const_mul, fun z : G => integral_mul_right_eq_self (μ := μ) (φ n) z⁻¹,
      hφ.integral_eq_one n, mul_one, hψ.integral_eq_one n]
  eventually_eq_zero U hU := by
    obtain ⟨V, hV, h⟩ := exists_nhds_one_split hU
    filter_upwards [hψ.eventually_eq_zero V hV, hφ.eventually_eq_zero V hV] with n h₁ h₂ m hm
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    by_cases hz : z ∈ V
    · have : m * z⁻¹ ∉ V := fun h' => hm (by simpa using h _ h' z hz)
      simp [h₂ _ this]
    · simp [h₁ _ hz]

omit [MeasurableSpace G] [SecondCountableTopology G] [BorelSpace G] [IsTopologicalGroup G]
  [CompactSpace G] in
/-- A continuous function of two variables is near its values at `1` in the second, uniformly in
the first, near `1`. -/
theorem eventually_abs_sub_le {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → G → ℝ} (hf : Continuous f.uncurry) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 (1 : G), ∀ x, |f x z - f x 1| ≤ ε := by
  have hopen : ∀ x ∈ (Set.univ : Set X), ∀ᶠ p in 𝓝 ((1 : G), x), |f p.2 p.1 - f p.2 1| ≤ ε := by
    intro x _
    have hc : Continuous fun p : G × X => |f p.2 p.1 - f p.2 1| :=
      ((hf.comp continuous_swap).sub (hf.comp (continuous_snd.prodMk continuous_const))).abs
    refine (hc.continuousAt.eventually_lt continuousAt_const ?_).mono fun p hp => hp.le
    simp [hε]
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (1 : G))
    (P := fun z x => |f x z - f x 1| ≤ ε) hopen] with z hz x
  exact hz x trivial

/-- Central functions on `SU(2)` are unchanged by inversion. -/
theorem apply_inv_of_conj {X : Type*} {f : specialUnitaryGroup (Fin 2) ℂ → X}
    (hf : ∀ k z, f (k * z * k⁻¹) = f z) (z : specialUnitaryGroup (Fin 2) ℂ) : f z⁻¹ = f z := by
  have hc : IsConj z z⁻¹ :=
    (SU2Rep.isConj_iff_re_eq z z⁻¹).2 (by rw [SU2Rep.coe_inv_su2]; simp)
  obtain ⟨k, hk⟩ := isConj_iff.1 hc
  rw [← hk, hf]

end ConjectureProofs.SymplecticVolume
