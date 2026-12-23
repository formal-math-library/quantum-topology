/-
Tests for the deformation of a map to its derivative.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Canon.Published3.Analysis.DeformToDerivative

/-!
# Tests for the deformation of a map to its derivative

* The arc `x ↦ (x, (1 + x)²)` becomes `x ↦ (x, 1 + 2 x + t x²)` at the time `t`, its tangent line
  for `t = 0`.
* The deformation starts at `f`, fixes the affine maps, keeps the value and the derivative at the
  origin, and consists of injective maps when `f` and its derivative at the origin are injective.
* It is continuous in the time and the point together when `f` is continuous and differentiable at
  the origin.
* At the time `s > 0` the deformation of an arc runs through its initial piece up to `s`, scaled up
  by the factor `1 / s` from the initial point.
-/

namespace Published3.DeformToDerivativeSanity

open Filter Set
open scoped Topology

/-- The deformation of a parabola to its tangent line. -/
theorem parabola (t x : ℝ) :
    deformToDerivative (fun x : ℝ => (x, (1 + x) ^ 2)) t x = (x, 1 + 2 * x + t * x ^ 2) := by
  by_cases h : t = 0
  · have h1 : HasDerivAt (fun x : ℝ => (x, (1 + x) ^ 2)) (1, 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).prodMk (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2)
    simp [deformToDerivative, h, fderiv_eq_smul_deriv, h1.deriv]
    ring
  · simp [deformToDerivative, h]
    field_simp
    ring

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F}

/-- At the time `1` the map is `f`. -/
theorem one (f : E → F) : deformToDerivative f 1 = f := by
  ext x
  simp [deformToDerivative]

/-- The value at the origin is kept. -/
theorem apply_zero (f : E → F) (t : ℝ) : deformToDerivative f t 0 = f 0 := by
  simp [deformToDerivative]

/-- The sum of a continuous linear map and a constant is not changed. -/
theorem affine (A : E →L[ℝ] F) (b : F) (t : ℝ) (x : E) :
    deformToDerivative (fun x => A x + b) t x = A x + b := by
  by_cases h : t = 0
  · simp [deformToDerivative, h]
  · simp [deformToDerivative, h, smul_smul]

/-- The derivative at the origin is kept. -/
theorem hasFDerivAt (hf : DifferentiableAt ℝ f 0) (t : ℝ) :
    HasFDerivAt (deformToDerivative f t) (fderiv ℝ f 0) 0 := by
  by_cases h : t = 0
  · have h1 : deformToDerivative f t = fun x => fderiv ℝ f 0 x + f 0 := by
      ext x
      simp [deformToDerivative, h]
    rw [h1]
    exact (fderiv ℝ f 0).hasFDerivAt.add_const _
  · have h1 : deformToDerivative f t = fun x => t⁻¹ • (f (t • x) - f 0) + f 0 := by
      ext x
      simp [deformToDerivative, h]
    rw [h1]
    have h2 : HasFDerivAt f (fderiv ℝ f 0) (t • (0 : E)) := by simpa using hf.hasFDerivAt
    refine ((((h2.comp (0 : E) ((hasFDerivAt_id (0 : E)).const_smul t)).sub_const
      (f 0)).const_smul t⁻¹).add_const (f 0)).congr_fderiv ?_
    ext x
    simp [smul_smul, h]

/-- An injective map with injective derivative at the origin is deformed through injective maps. -/
theorem injective (hf : Function.Injective f) (hd : Function.Injective (fderiv ℝ f 0)) (t : ℝ) :
    Function.Injective (deformToDerivative f t) := by
  intro x y h
  by_cases ht : t = 0
  · exact hd (by simpa [deformToDerivative, ht] using h)
  · simpa [deformToDerivative, ht, hf.eq_iff] using h

/-- The deformation is continuous in the time and the point together. -/
theorem continuous (hf : Continuous f) (hd : DifferentiableAt ℝ f 0) :
    Continuous fun p : ℝ × E => deformToDerivative f p.1 p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t₀, x₀⟩ => ?_
  by_cases h : t₀ = 0
  · subst h
    have h1 : Tendsto (fun p : ℝ × E => deformToDerivative f p.1 p.2 - (fderiv ℝ f 0 p.2 + f 0))
        (𝓝 (0, x₀)) (𝓝 0) := by
      refine NormedAddGroup.tendsto_nhds_zero.2 fun ε hε => ?_
      have h2 := hd.hasFDerivAt.isLittleO.def (c := ε / (‖x₀‖ + 1)) (by positivity)
      have h3 : Tendsto (fun p : ℝ × E => p.1 • p.2) (𝓝 (0, x₀)) (𝓝 0) := by
        have h3 : Continuous fun p : ℝ × E => p.1 • p.2 := by fun_prop
        simpa using h3.tendsto ((0 : ℝ), x₀)
      filter_upwards [h3.eventually h2, (continuous_snd.norm.tendsto
        ((0 : ℝ), x₀)).eventually_lt_const (lt_add_one ‖x₀‖)] with p hp hx
      by_cases ht : p.1 = 0
      · simpa [deformToDerivative, ht] using hε
      · have h4 : deformToDerivative f p.1 p.2 - (fderiv ℝ f 0 p.2 + f 0) =
            p.1⁻¹ • (f (p.1 • p.2) - f 0 - fderiv ℝ f 0 (p.1 • p.2)) := by
          simp [deformToDerivative, ht, smul_sub, smul_smul]
        have h5 : 0 < |p.1| := abs_pos.2 ht
        rw [h4, norm_smul, norm_inv, Real.norm_eq_abs]
        rw [sub_zero (p.1 • p.2), norm_smul, Real.norm_eq_abs] at hp
        calc |p.1|⁻¹ * _ ≤ |p.1|⁻¹ * (ε / (‖x₀‖ + 1) * (|p.1| * ‖p.2‖)) := by gcongr
          _ = ε / (‖x₀‖ + 1) * ‖p.2‖ := by field_simp
          _ < ε / (‖x₀‖ + 1) * (‖x₀‖ + 1) := by gcongr
          _ = ε := by field_simp
    have h2 : Continuous fun p : ℝ × E => fderiv ℝ f 0 p.2 + f 0 := by fun_prop
    have h3 := h1.add h2.continuousAt
    simp only [sub_add_cancel, zero_add] at h3
    simpa [ContinuousAt, deformToDerivative] using h3
  · have h1 : (fun p : ℝ × E => p.1⁻¹ • (f (p.1 • p.2) - f 0) + f 0) =ᶠ[𝓝 (t₀, x₀)]
        fun p : ℝ × E => deformToDerivative f p.1 p.2 := by
      filter_upwards [(continuous_fst.tendsto (t₀, x₀)).eventually_ne h] with p hp
      simp [deformToDerivative, hp]
    refine ContinuousAt.congr ?_ h1
    have h2 : ContinuousAt (fun p : ℝ × E => p.1⁻¹) (t₀, x₀) := continuousAt_fst.inv₀ h
    fun_prop

/-- At the time `s > 0` the deformation of an arc runs through its initial piece up to `s`, scaled
up by the factor `1 / s` from the initial point. -/
theorem image_Icc (α : ℝ → F) {s : ℝ} (hs : 0 < s) :
    deformToDerivative α s '' Icc 0 1 = AffineMap.homothety (α 0) s⁻¹ '' (α '' Icc 0 s) := by
  have h1 : Icc 0 s = (fun x => s * x) '' Icc 0 1 := by
    rw [image_mul_left_Icc hs.le zero_le_one, mul_zero, mul_one]
  rw [h1, image_image, image_image]
  refine image_congr fun x _ => ?_
  simp [deformToDerivative, hs.ne', AffineMap.homothety_apply]

end Published3.DeformToDerivativeSanity
