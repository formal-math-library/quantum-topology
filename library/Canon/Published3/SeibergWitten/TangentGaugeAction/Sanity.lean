/-
Tests for the gauge action on tangent vectors of Seiberg-Witten configurations.
-/
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.GaugeRotationField
import Canon.Published3.SeibergWitten.GaugeAction
import Canon.Published3.SeibergWitten.TangentGaugeAction
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Published3.SeibergWitten.tangentGaugeAction`

* It is the derivative of `Published3.SeibergWitten.gaugeAction`, at every configuration.
* It is a linear action of the group of maps to the circle, and keeps smooth tangent vectors smooth.
* Example on flat space: the constant `i`.
-/

namespace Published3.SeibergWitten.TangentGaugeActionTest

open scoped Manifold ContDiff
open Set Quaternion Manifold _root_.SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {u : (x : M) → TangentSpace I x} (γ δ : M → Circle) (v w : M → ℍ[ℝ] × (Fin 3 → ℝ))

/-- **It is the derivative of the gauge action**, at every configuration `c`. -/
theorem hasDerivAt_gaugeAction (c : M → ℍ[ℝ] × (Fin 3 → ℝ)) (x : M) :
    HasDerivAt (fun t : ℝ => gaugeAction he u (fun y => γ y) (c + t • v) x)
      (tangentGaugeAction he u γ v x) 0 := by
  have h (t : ℝ) : gaugeAction he u (fun y => γ y) (c + t • v) x =
      gaugeAction he u (fun y => γ y) c x + t • tangentGaugeAction he u γ v x := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp [gaugeAction, tangentGaugeAction, spinorSMul, add_mul]
    · simp [gaugeAction, tangentGaugeAction]
      ring
  simp only [h]
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (tangentGaugeAction he u γ v x)).const_add
    (gaugeAction he u (fun y => γ y) c x)

/-- The constant `1` acts trivially. -/
theorem tangentGaugeAction_one : tangentGaugeAction he u 1 v = v := by
  refine funext fun x => Prod.ext ?_ rfl
  simp [tangentGaugeAction, spinorSMul]

/-- A product acts by one factor after the other. -/
theorem tangentGaugeAction_mul (hu : ∀ x, u x ≠ 0) :
    tangentGaugeAction he u (γ * δ) v =
      tangentGaugeAction he u γ (tangentGaugeAction he u δ v) := by
  refine funext fun x => Prod.ext ?_ rfl
  change spinorSMul _ _ _ = spinorSMul _ _ (spinorSMul _ _ _)
  rw [spinorSMul_spinorSMul (direction_sq_add_sq_add_sq he u (hu x)), Pi.mul_apply, Circle.coe_mul,
    mul_inv, mul_comm]

/-- The action is linear. -/
theorem tangentGaugeAction_add_smul (r : ℝ) :
    tangentGaugeAction he u γ (v + r • w) =
      tangentGaugeAction he u γ v + r • tangentGaugeAction he u γ w := by
  refine funext fun x => Prod.ext ?_ rfl
  simp [tangentGaugeAction, spinorSMul, add_mul]

/-- If `u` is smooth and has no zero, smooth maps to the circle keep smooth tangent vectors
smooth. -/
theorem contMDiff_tangentGaugeAction
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hγ : ContMDiff I (𝓡 1) ∞ γ) (hv : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ v) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (tangentGaugeAction he u γ v) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h₁ : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (((γ x)⁻¹ : Circle) : ℂ) :=
    contMDiff_coe_sphere.comp hγ.inv
  have h₂ := contMDiff_re_sub_im_smul_imQ (contMDiff_direction he u hu hu0) h₁
  have h₃ := contDiff_mul.contMDiff.comp ((contDiff_fst.contMDiff.comp hv).prodMk_space h₂)
  exact h₃.prodMk_space (contDiff_snd.contMDiff.comp hv)

/-- On flat space, with the third coordinate field, the constant `i` divides the spinor `1` by `i`,
which is right multiplication by `k`, and keeps the one-form. -/
theorem tangentGaugeAction_I (b x : Fin 3 → ℝ) :
    tangentGaugeAction isLocalFrameOn_stdFrame (stdFrame 2)
      (fun _ => ⟨Complex.I, by simp [Submonoid.unitSphere]⟩) (fun _ => (1, b)) x =
        (⟨0, 0, 0, 1⟩, b) := by
  refine Prod.ext ?_ rfl
  simp only [tangentGaugeAction, direction_frame_eq]
  ext <;> simp [spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]

end Published3.SeibergWitten.TangentGaugeActionTest
