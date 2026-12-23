/-
Tests for the infinitesimal gauge action on Seiberg-Witten configurations.
-/
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.GaugeGroup.Exponential
import Canon.Published3.SeibergWitten.InfinitesimalGauge

/-!
# Tests for `Published3.SeibergWitten.infinitesimalGauge`

The operator is the derivative at `t = 0` of the action of the gauge transformations `exp (i t f)`.
It is linear, of first order with the principal symbol `v ↦ (0, 2 v)`.  A constant function fixes
the configurations with spinor `0`, and where the spinor does not vanish only `f = 0` gives the
variation `0`.  On flat space, for the spinor `1` and the third coordinate field, the first
coordinate function gives `(x₀ k, 2 dx₀)`.
-/

namespace Published3.SeibergWitten.InfinitesimalGaugeTest

open scoped Manifold ContDiff
open Set Quaternion Manifold _root_.SeibergWitten

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **The derivative of the gauge action.**  For every configuration `(ψ, A₀ + i a)` and every
function `f` that is differentiable at `x`, the value at `x` of `exp (i t f) · (ψ, A) = (exp (i t
f)⁻¹ ψ, A + 2 exp (i t f)⁻¹ d exp (i t f))` has at `t = 0` the derivative
`infinitesimalGauge he u ψ f x`. -/
theorem hasDerivAt_gaugeAction (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) (a : M → Fin 3 → ℝ) {f : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    HasDerivAt (fun t : ℝ =>
        (spinorSMul (direction he u x) (Complex.exp (((t * f x : ℝ) : ℂ) * Complex.I))⁻¹ (ψ x),
          fun i => a x i + 2 * ((Complex.exp (((t * f x : ℝ) : ℂ) * Complex.I))⁻¹ *
            frameDeriv e i (fun y => Complex.exp (((t * f y : ℝ) : ℂ) * Complex.I)) x).im))
      (infinitesimalGauge he u ψ f x) 0 := by
  refine HasDerivAt.prodMk ?_ (hasDerivAt_pi.2 fun i => ?_)
  · have hfun : (fun t : ℝ => spinorSMul (direction he u x)
        (Complex.exp (((t * f x : ℝ) : ℂ) * Complex.I))⁻¹ (ψ x)) =
        fun t : ℝ => ψ x * (Real.cos (t * f x) • (1 : ℍ[ℝ])
          + Real.sin (t * f x) • imQ (direction he u x)) := by
      funext t
      have hcoe : ∀ r : ℝ, (r : ℍ[ℝ]) = r • 1 := fun r => by ext <;> simp
      rw [spinorSMul, ← Complex.exp_neg, ← neg_mul, ← Complex.ofReal_neg,
        Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_neg, Real.sin_neg,
        neg_smul, sub_neg_eq_add, hcoe]
    rw [hfun]
    have hcos := (Real.hasDerivAt_cos (0 * f x)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const (f x))
    have hsin := (Real.hasDerivAt_sin (0 * f x)).comp (0 : ℝ)
      ((hasDerivAt_id (0 : ℝ)).mul_const (f x))
    refine (((hcos.smul_const (1 : ℍ[ℝ])).add
      (hsin.smul_const (imQ (direction he u x)))).const_mul (ψ x)).congr_deriv ?_
    simp [spinorSMul]
  · have hfun : (fun t : ℝ => a x i + 2 * ((Complex.exp (((t * f x : ℝ) : ℂ) * Complex.I))⁻¹ *
        frameDeriv e i (fun y => Complex.exp (((t * f y : ℝ) : ℂ) * Complex.I)) x).im) =
        fun t : ℝ => a x i + 2 * (t * frameDeriv e i f x) := by
      funext t
      have ht : frameDeriv e i (fun y => t * f y) x = t * frameDeriv e i f x :=
        frameDeriv_clm_apply e i (t • ContinuousLinearMap.id ℝ ℝ) hf
      rw [frameDeriv_expI (f := fun y => t * f y) (hf.const_smul t) i, ht, mul_smul_comm,
        mul_comm Complex.I, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
      simp
    rw [hfun]
    refine ((((hasDerivAt_id (0 : ℝ)).mul_const (frameDeriv e i f x)).const_mul 2).const_add
      (a x i)).congr_deriv ?_
    simp

/-- The operator is additive on differentiable functions. -/
theorem infinitesimalGauge_add (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) {f g : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    infinitesimalGauge he u ψ (fun y => f y + g y) x =
      infinitesimalGauge he u ψ f x + infinitesimalGauge he u ψ g x := by
  simp only [infinitesimalGauge, frameDeriv_fun_add e _ hf hg]
  exact (gaugeBlock he u x (ψ x)).map_add (f x, fun i => frameDeriv e i f x)
    (g x, fun i => frameDeriv e i g x)

/-- **First order.**  The product with a function `h` gives `h` times the value and the principal
symbol `(0, 2 dh)` times `f`. -/
theorem infinitesimalGauge_mul (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (ψ : M → ℍ[ℝ]) {f h : M → ℝ} {x : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (hh : MDifferentiableAt I 𝓘(ℝ) h x) :
    infinitesimalGauge he u ψ (fun y => h y * f y) x =
      h x • infinitesimalGauge he u ψ f x + (0, fun i => 2 * f x * frameDeriv e i h x) := by
  simp only [infinitesimalGauge, frameDeriv_fun_mul e _ hh hf]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [gaugeBlock, mul_smul]
  · simp only [gaugeBlock, LinearMap.coe_mk, AddHom.coe_mk, Prod.smul_snd, Prod.snd_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- The constant gauge transformations fix the configurations with spinor `0`: such a configuration
is reducible, and the operator vanishes on the constants. -/
theorem infinitesimalGauge_const (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (c : ℝ) (x : M) :
    infinitesimalGauge he u (fun _ => 0) (fun _ => c) x = 0 := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp [infinitesimalGauge, gaugeBlock, spinorSMul]
  · simp [infinitesimalGauge, gaugeBlock, frameDeriv_fun_const]

/-- Where neither the spinor nor the field `u` vanishes, a function that gives the variation `0`
vanishes: the gauge group acts freely on the irreducible configurations. -/
theorem eq_zero_of_infinitesimalGauge_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) {ψ : M → ℍ[ℝ]} {f : M → ℝ} {x : M} (hψ : ψ x ≠ 0)
    (hu : direction he u x ≠ 0) (h : infinitesimalGauge he u ψ f x = 0) : f x = 0 := by
  have h1 : f x • spinorSMul (direction he u x) Complex.I (ψ x) = 0 :=
    neg_eq_zero.1 (congrArg Prod.fst h)
  refine (smul_eq_zero.1 h1).resolve_right fun h2 => hu ?_
  have h3 : imQ (direction he u x) = 0 := by
    simpa [spinorSMul, hψ] using h2
  funext i
  fin_cases i
  · exact congrArg QuaternionAlgebra.imI h3
  · exact congrArg QuaternionAlgebra.imJ h3
  · exact congrArg QuaternionAlgebra.imK h3

end General

/-- **Example.**  On flat space with the spinor `1` and the third coordinate field, the first
coordinate function gives the spinor `-(i x₀) = x₀ k` and the one-form `2 dx₀`: multiplication by
`i` is right multiplication by `-k`. -/
theorem infinitesimalGauge_coordinate (x : Fin 3 → ℝ) :
    infinitesimalGauge isLocalFrameOn_stdFrame (stdFrame 2) (fun _ => 1) (fun y => y 0) x =
      (⟨0, 0, 0, x 0⟩, ![2, 0, 0]) := by
  have hd : ∀ i, frameDeriv stdFrame i (fun y : Fin 3 → ℝ => y 0) x = if i = 0 then 1 else 0 := by
    intro i
    rw [frameDeriv_stdFrame_apply, (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) x).fderiv]
    simp [Pi.single_apply, eq_comm]
  refine Prod.ext ?_ (funext fun i => ?_)
  · simp only [infinitesimalGauge, gaugeBlock, LinearMap.coe_mk, AddHom.coe_mk,
      direction_frame_eq]
    ext <;> simp [spinorSMul, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  · fin_cases i <;> simp [infinitesimalGauge, gaugeBlock, hd]

end Published3.SeibergWitten.InfinitesimalGaugeTest
