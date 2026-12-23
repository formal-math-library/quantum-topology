/-
Tests for the harmonic gauge transformations of a three-manifold.
-/
import Canon.Lemmas.Manifold.TorusFrame
import Canon.Lemmas.SeibergWitten.GaugeEquivariance
import Canon.Lemmas.SeibergWitten.GaugeGroup.Exponential
import Canon.Published3.SeibergWitten.GaugeAction
import Canon.Published3.SeibergWitten.HarmonicGauge

/-!
# Tests for `Published3.SeibergWitten.gaugeForm` and `Published3.SeibergWitten.harmonicGauge`

The gauge transformation `exp (i f)` has the one-form `df`, and a gauge transformation changes the
connections by twice its one-form. The one-form is closed, so a gauge transformation is harmonic
when it is co-closed. On a closed manifold every gauge transformation is a harmonic one times some
`exp (i f)`, and `exp (i f)` is harmonic only for a locally constant `f`. On the flat three-torus
`exp (2 π i x₀)` is harmonic and `exp (i cos (2 π x₀))` is not.
-/

namespace Published3.SeibergWitten.HarmonicGaugeTest

open scoped _root_.Manifold ContDiff
open Set _root_.Manifold MeasureTheory Quaternion _root_.Manifold.FrameHodge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The gauge transformation `exp (i f)` has the one-form `df`. -/
theorem gaugeForm_exp {f : M → ℝ} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    gaugeForm e (fun y => Complex.exp (f y * Complex.I)) x = fun i => frameDeriv e i f x := by
  funext i
  rw [gaugeForm, _root_.SeibergWitten.frameDeriv_expI hf i, mul_smul_comm, mul_comm Complex.I,
    inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  simp

/-- **Example.**  On flat space the gauge transformation `exp (i t x₀)` has the one-form `t dx₀`. -/
theorem gaugeForm_stdFrame (t : ℝ) (x : Fin 3 → ℝ) :
    gaugeForm stdFrame (fun y : Fin 3 → ℝ => Complex.exp ((t * y 0 : ℝ) * Complex.I)) x =
      ![t, 0, 0] := by
  have hf : HasFDerivAt (fun y : Fin 3 → ℝ => t * y 0) _ x :=
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).const_mul t
  rw [gaugeForm_exp hf.differentiableAt.mdifferentiableAt]
  funext i
  rw [frameDeriv_stdFrame_apply, hf.fderiv]
  fin_cases i <;> simp

variable [IsManifold I ∞ M] {he : IsLocalFrameOn I E ∞ e univ}

/-- A gauge transformation `γ` changes the connections by twice its one-form. -/
theorem gaugeAction_snd (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (γ : M → ℂ) (c : M → ℍ[ℝ] × (Fin 3 → ℝ)) (x : M) :
    (gaugeAction he u γ c x).2 = (c x).2 + 2 • gaugeForm e γ x := by
  funext i
  simp [gaugeAction, gaugeForm]

section Harmonic

/-- The one-form of a smooth gauge transformation is smooth. -/
theorem contMDiff_gaugeForm (he : IsLocalFrameOn I E ∞ e univ) (γ : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (gaugeForm e fun x => (γ x : ℂ)) := by
  refine contMDiff_pi_space.2 fun i => ?_
  have h := contMDiff_coe_circle γ
  have hd := contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) h
  refine (Complex.imCLM.contMDiff.comp ((ContinuousLinearMap.mul ℝ ℂ).contMDiff.comp
    ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contMDiff.comp h) |>.clm_apply hd)).congr fun x => ?_
  rw [gaugeForm, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rfl

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- The one-form of a smooth gauge transformation is closed. -/
theorem frameCurl_gaugeForm (γ : C^∞⟮I, M; 𝓡 1, Circle⟯) (k : Fin 3) (x : M) :
    frameCurl he (fun i y => gaugeForm e (fun z => (γ z : ℂ)) y i) k x = 0 := by
  have h := _root_.SeibergWitten.frameDeriv_im_conj_mul_frameDeriv_sub he (contMDiff_coe_circle γ)
    (fun x => Circle.norm_coe _) (k + 1) (k + 2) x
  simp only [frameCurl, gaugeForm, ← Circle.coe_inv, Circle.coe_inv_eq_conj]
  rw [h, sub_self]

/-- A gauge transformation is harmonic when its one-form is co-closed. -/
theorem mem_harmonicGauge_iff (γ : C^∞⟮I, M; 𝓡 1, Circle⟯) : γ ∈ harmonicGauge he ↔
    ∀ x, codifferential he (fun i y => gaugeForm e (fun z => (γ z : ℂ)) y i) x = 0 :=
  (mem_harmonicForms he).trans
    ⟨fun h => h.2.2, fun h => ⟨contMDiff_gaugeForm he γ, frameCurl_gaugeForm γ, h⟩⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [CompactSpace M]
  [T2Space M]

/-- On a closed manifold a gauge transformation `exp (i f)` is harmonic only when `f` is locally
constant. -/
theorem frameDeriv_eq_zero_of_mem_harmonicGauge {γ : C^∞⟮I, M; 𝓡 1, Circle⟯}
    (hγ : γ ∈ harmonicGauge he) {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (h : ∀ x, γ x = Circle.exp (f x)) (i : Fin 3) (x : M) : frameDeriv e i f x = 0 := by
  have h1 : gaugeForm e (fun x => (γ x : ℂ)) = fun x i => frameDeriv e i f x := by
    funext x
    rw [← gaugeForm_exp (hf.mdifferentiableAt (by simp))]
    simp only [h, Circle.coe_exp]
  have h2 := eq_zero_of_mem_harmonicForms he hγ hf fun x k => congrFun (congrFun h1 x) k
  exact congrFun (congrFun (h1.symm.trans h2) x) i

/-- **Every gauge transformation of a closed manifold is a harmonic one times `exp (i f)`.** -/
theorem exists_mem_harmonicGauge_mul_exp (he : IsLocalFrameOn I E ∞ e univ)
    (γ : C^∞⟮I, M; 𝓡 1, Circle⟯) :
    ∃ δ ∈ harmonicGauge he, ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      ∀ x, γ x = δ x * Circle.exp (f x) := by
  obtain ⟨h, f, hh, hf, hγ⟩ := exists_harmonic_add_frameDeriv he (contMDiff_gaugeForm he γ)
    (frameCurl_gaugeForm γ)
  let ε : C^∞⟮I, M; 𝓡 1, Circle⟯ := ⟨fun x => Circle.exp (f x), contMDiff_circleExp.comp hf⟩
  have hε : gaugeForm e (fun x => (ε x : ℂ)) = fun x i => frameDeriv e i f x := by
    funext x
    rw [← gaugeForm_exp (hf.mdifferentiableAt (by simp))]
    rfl
  refine ⟨γ * ε⁻¹, ?_, f, hf, fun x => (inv_mul_cancel_right (γ x) (ε x)).symm⟩
  have h1 := gaugeForm_mul (e := e) (γ * ε⁻¹) ε
  rw [inv_mul_cancel_right, hε] at h1
  have h2 : gaugeForm e (fun x => ((γ * ε⁻¹) x : ℂ)) = h := by
    funext x k
    have h3 := congrFun (congrFun h1 x) k
    rw [hγ x k] at h3
    exact (add_right_cancel h3).symm
  exact (congrArg (· ∈ harmonicForms he) h2).mpr hh

end Harmonic

section Torus

open FlatTorus

/-- **Example.** On the flat three-torus the map `exp (2 π i x₀)` is a harmonic gauge transformation
with the one-form `2 π dx₀`. -/
theorem exists_mem_harmonicGauge_torus :
    ∃ γ ∈ harmonicGauge (isLocalFrameOn_torusFrame (d := 3)),
      ∀ q, gaugeForm torusFrame (fun x => (γ x : ℂ)) q = ![2 * Real.pi, 0, 0] := by
  have := finrank_real_complex_fact'
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := (2 * Real.pi) • EuclideanSpace.proj 0
  have h0 : (fun q : FlatTorus 3 => (AddCircle.toCircle (q 0) : ℂ)) ∘ proj =
      fun x => Complex.exp (L x * Complex.I) := by
    funext x
    simp [proj, AddCircle.toCircle_apply_mk, Circle.coe_exp, L]
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun q : FlatTorus 3 => (AddCircle.toCircle (q 0) : ℂ) := by
    rw [contMDiff_iff_contDiff_comp_proj, h0]
    exact ((Complex.ofRealCLM.contDiff.comp L.contDiff).mul contDiff_const).cexp
  let γ : C^∞⟮𝓡 3, FlatTorus 3; 𝓡 1, Circle⟯ := ⟨fun q => AddCircle.toCircle (q 0),
    h1.codRestrict_sphere fun q => mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩
  have h2 : ∀ q, gaugeForm torusFrame (fun x => (γ x : ℂ)) q = ![2 * Real.pi, 0, 0] := fun q => by
    obtain ⟨x, rfl⟩ := proj_surjective q
    have hG : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
        (Complex.I * Complex.exp (L x * Complex.I)) (L x) := by
      simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := L x)).mul_const Complex.I).cexp
    have hd := (hG.hasFDerivAt.comp x L.hasFDerivAt).fderiv
    have hx : ((γ (proj x) : Circle) : ℂ) = Complex.exp (L x * Complex.I) := congrFun h0 x
    funext i
    have h3 : frameDeriv torusFrame i (fun x => (γ x : ℂ)) (proj x) =
        L (EuclideanSpace.single i 1) • (Complex.I * Complex.exp (L x * Complex.I)) := by
      rw [frameDeriv_torusFrame_proj, show (fun x => (γ x : ℂ)) ∘ proj = _ from h0]
      exact congrArg (· (EuclideanSpace.single i 1)) hd
    rw [gaugeForm, h3, hx, mul_smul_comm, mul_comm Complex.I,
      inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
    fin_cases i <;> simp [L]
  refine ⟨γ, (mem_harmonicGauge_iff γ).2 fun q => ?_, h2⟩
  simp [codifferential, h2, frameDeriv_constant, frameDivergence_torusFrame]

/-- **Counterexample.** On the flat three-torus the gauge transformation `exp (i cos (2 π x₀))` is
not harmonic. -/
theorem exists_notMem_harmonicGauge_torus :
    ∃ γ : C^∞⟮𝓡 3, FlatTorus 3; 𝓡 1, Circle⟯, γ ∉ harmonicGauge isLocalFrameOn_torusFrame := by
  have h0 : (fun q : FlatTorus 3 => (AddCircle.toCircle (q 0) : ℂ).re) ∘ proj =
      fun x => Real.cos (2 * Real.pi * x 0) := by
    funext x
    rw [Function.comp_apply, proj, AddCircle.toCircle_apply_mk, Circle.coe_exp,
      Complex.exp_ofReal_mul_I_re, div_one]
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun q : FlatTorus 3 => (AddCircle.toCircle (q 0) : ℂ).re := by
    rw [contMDiff_iff_contDiff_comp_proj, h0]
    fun_prop
  refine ⟨⟨fun q => Circle.exp _, contMDiff_circleExp.comp hf⟩, fun h => ?_⟩
  have h1 := frameDeriv_eq_zero_of_mem_harmonicGauge h hf (fun _ => rfl) 0
    (proj (EuclideanSpace.single 0 4⁻¹))
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have h2 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 3) => Real.cos (2 * Real.pi * x 0)) _
      (EuclideanSpace.single 0 4⁻¹) := (L.hasFDerivAt.const_mul (2 * Real.pi)).cos
  rw [frameDeriv_torusFrame_proj, h0, h2.fderiv] at h1
  have h3 : 2 * Real.pi * 4⁻¹ = Real.pi / 2 := by ring
  simp [L, h3, Real.pi_ne_zero] at h1

end Torus

end Published3.SeibergWitten.HarmonicGaugeTest
