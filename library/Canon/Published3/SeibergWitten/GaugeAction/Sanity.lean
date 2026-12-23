/-
Tests for the gauge action on Seiberg-Witten configurations.
-/
import Canon.Published3.SeibergWitten.GaugeAction
import Canon.Published3.SeibergWitten.InfinitesimalGauge.Sanity
import Canon.SeibergWitten.Gauge.Sanity
import Canon.SeibergWitten.MonopoleGaugeEquivalent.Sanity

/-!
# Tests for `Published3.SeibergWitten.gaugeAction`

* It is an action of the group of maps to the circle.  The map `exp (i f)` adds `2 df` to the
  connection, and the derivative along `f` is the infinitesimal gauge action.
* On closed manifolds it is the action whose graph is `SeibergWitten.GaugeCarries`, its orbits are
  the gauge equivalence classes of smooth configurations, and it preserves monopoles.
* Examples on flat space: the constant `i`, and a plane wave.
-/

namespace Published3.SeibergWitten.GaugeActionTest

open scoped Manifold ContDiff ComplexConjugate
open Set Quaternion Manifold MeasureTheory _root_.SeibergWitten

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {u : (x : M) → TangentSpace I x} (c : M → ℍ[ℝ] × (Fin 3 → ℝ))

/-- The constant `1` acts trivially. -/
theorem gaugeAction_one : gaugeAction he u (fun _ => 1) c = c := by
  refine funext fun x => Prod.ext ?_ (funext fun i => ?_)
  · simp [gaugeAction, spinorSMul]
  · simp [gaugeAction, frameDeriv_fun_const]

/-- A product acts by one factor after the other. -/
theorem gaugeAction_mul (hu : ∀ x, u x ≠ 0) {γ δ : M → ℂ} {x : M}
    (hγ : MDifferentiableAt I 𝓘(ℝ, ℂ) γ x) (hδ : MDifferentiableAt I 𝓘(ℝ, ℂ) δ x)
    (hγ0 : γ x ≠ 0) (hδ0 : δ x ≠ 0) :
    gaugeAction he u (fun y => γ y * δ y) c x =
      gaugeAction he u γ (gaugeAction he u δ c) x := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · change spinorSMul _ _ _ = spinorSMul _ _ (spinorSMul _ _ _)
    rw [spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu x)), mul_inv, mul_comm]
  · have h : (γ x * δ x)⁻¹ * (γ x * frameDeriv e i δ x + frameDeriv e i γ x * δ x) =
        (δ x)⁻¹ * frameDeriv e i δ x + (γ x)⁻¹ * frameDeriv e i γ x := by
      field_simp
    simp only [gaugeAction, frameDeriv_fun_mul e i hγ hδ, h, Complex.add_im]
    ring

/-- The gauge transformation `exp (i f)` multiplies the spinor by `exp (-i f)` and adds `2 df` to
the one-form of the connection. -/
theorem gaugeAction_exp {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    gaugeAction he u (fun y => Complex.exp (f y * Complex.I)) c x =
      (spinorSMul (direction he u x) (Complex.exp (-(f x * Complex.I))) (c x).1,
        fun i => (c x).2 i + 2 * frameDeriv e i f x) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [gaugeAction, Complex.exp_neg]
  · simp only [gaugeAction]
    rw [frameDeriv_expI hf i, mul_smul_comm, mul_comm Complex.I,
      inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
    simp

/-- The derivative at `t = 0` of the action of `exp (i t f)` is the infinitesimal gauge action of
the function `f`. -/
theorem hasDerivAt_gaugeAction {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    HasDerivAt
      (fun t : ℝ => gaugeAction he u (fun y => Complex.exp (((t * f y : ℝ) : ℂ) * Complex.I)) c x)
      (infinitesimalGauge he u (fun y => (c y).1) f x) 0 :=
  InfinitesimalGaugeTest.hasDerivAt_gaugeAction he u (fun y => (c y).1) (fun y => (c y).2) hf

end General

section Closed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)

include hu hu0 in
/-- On configurations of class `L²_1` of a closed manifold, `SeibergWitten.GaugeCarries` is the
graph of the action. -/
theorem gaugeCarries_iff {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ) (h1 : ∀ x, ‖γ x‖ = 1)
    (c c' : Configuration he) :
    GaugeCarries he u γ c c' ↔
      (fun x => (c'.1 x).1) =ᵐ[frameVolume e] gaugeAction he u γ fun x => (c.1 x).1 := by
  rw [gaugeCarries_iff_of_contMDiff he ⟨hu, hu0⟩ hγ h1]
  refine Filter.eventually_congr (ae_of_all _ fun x => ?_)
  simp only [gaugeAction, Prod.ext_iff, funext_iff, Complex.inv_eq_conj (h1 x)]

variable {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {c c' : SmoothConfiguration I M}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- Smooth configurations are gauge equivalent when they lie in one orbit of the action. -/
theorem gaugeEquivalence_iff :
    (monopoleGaugeEquivalence he u hu hu0 η).2 c c' ↔
      ∃ γ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ γ ∧ (∀ x, ‖γ x‖ = 1) ∧
        ⇑c' = gaugeAction he u γ c := by
  simp only [monopoleGaugeEquivalence, funext_iff (f := ⇑c'), Prod.ext_iff, gaugeAction]
  simp only [funext_iff]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The action carries monopoles to monopoles. -/
theorem isMonopole_of_eq_gaugeAction {γ : M → ℂ} (hγ : ContMDiff I 𝓘(ℝ, ℂ) ∞ γ)
    (h1 : ∀ x, ‖γ x‖ = 1) (h : (monopoleGaugeEquivalence he u hu hu0 η).1 c)
    (hc : ⇑c' = gaugeAction he u γ c) : (monopoleGaugeEquivalence he u hu hu0 η).1 c' :=
  monopoleGaugeEquivalence_fst_of_snd h ((gaugeEquivalence_iff hu hu0).2 ⟨γ, hγ, h1, hc⟩)

end Closed

/-! ### Examples -/

/-- On flat space, with the third coordinate field, the constant `i` divides the spinor `1` by `i`,
which is right multiplication by `k`, and keeps the connection. -/
theorem gaugeAction_I (a x : Fin 3 → ℝ) :
    gaugeAction isLocalFrameOn_stdFrame (stdFrame 2) (fun _ => Complex.I) (fun _ => (1, a)) x =
      (⟨0, 0, 0, 1⟩, a) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [gaugeAction, direction_frame_eq]
    ext <;> simp [spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · simp [gaugeAction, frameDeriv_fun_const]

/-- On flat space the plane wave `exp (i x₀)` adds the one-form `2 dx₀` to the connection. -/
theorem gaugeAction_wave (a x : Fin 3 → ℝ) :
    (gaugeAction isLocalFrameOn_stdFrame (stdFrame 2)
      (fun y => Complex.exp (y 0 * Complex.I)) (fun _ => (0, a)) x).2 = a + ![2, 0, 0] := by
  have hd : HasFDerivAt (fun y : Fin 3 → ℝ => y 0) (ContinuousLinearMap.proj 0) x :=
    hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x
  rw [gaugeAction_exp _ _ hd.differentiableAt.mdifferentiableAt]
  funext i
  change a i + 2 * frameDeriv stdFrame i (fun y => y 0) x = _
  rw [frameDeriv_stdFrame_apply, hd.fderiv]
  fin_cases i <;> simp

end Published3.SeibergWitten.GaugeActionTest
