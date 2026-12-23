import Canon.Lemmas.Manifold.Dolbeault.Naturality
import Canon.Lemmas.Manifold.DifferentialForm.ChartIndependence
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Published3.Complex.ConjugateDifferential

/-!
# The operator `d^c`: values and properties
-/

namespace Published3

open Manifold
open scoped Manifold ContDiff
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : ℕ}

/-- Scaling the arguments of a complex valued form is the library's `Manifold.rotateForm`. -/
theorem scaleArguments_eq_rotateForm (c : ℂ)
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    scaleArguments c η = rotateForm c η := rfl

/-- Multiplying all arguments by `-c` instead of `c` multiplies a form of degree `q` by
`(-1) ^ q`. -/
theorem scaleArguments_neg (c : ℂ) (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] V) :
    scaleArguments (-c) η = (-1 : ℝ) ^ q • scaleArguments c η := by
  funext x
  refine ContinuousAlternatingMap.ext (M := E) fun v => ?_
  change (show E [⋀^Fin q]→L[ℝ] V from η x) (fun i => (-c) • v i) =
    (-1 : ℝ) ^ q • (show E [⋀^Fin q]→L[ℝ] V from η x) fun i => c • v i
  have h := (show E [⋀^Fin q]→L[ℝ] V from η x).map_smul_univ (fun _ => (-1 : ℝ))
    (fun i => c • v i)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  congr 1
  funext i
  rw [neg_smul, neg_smul, one_smul]

/-- Link. On complex valued forms `2 ∂̄ = d - i d^c`, hence `d^c = i (∂̄ - ∂)`. -/
theorem dolbeault_eq_extDeriv_sub_dc [IsManifold 𝓘(ℂ, E) ω X]
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) (x : X) (v : Fin (q + 1) → E) :
    2 * dolbeault η x v = extDeriv 𝓘(ℝ, E) η x v - I * dc η x v := by
  have h1 : scaleArguments I η = (-1 : ℝ) ^ q • scaleArguments (-I) η := by
    rw [scaleArguments_neg, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have h2 : dc η = -scaleArguments I (extDeriv 𝓘(ℝ, E) (scaleArguments (-I) η)) := by
    rw [dc, h1, Manifold.extDeriv_smul, scaleArguments_neg]
    have h3 : scaleArguments I ((-1 : ℝ) ^ q • extDeriv 𝓘(ℝ, E) (scaleArguments (-I) η)) =
        (-1 : ℝ) ^ q • scaleArguments I (extDeriv 𝓘(ℝ, E) (scaleArguments (-I) η)) := rfl
    rw [h3, smul_smul, pow_succ, mul_assoc, mul_comm (-1 : ℝ), ← mul_assoc, ← mul_pow,
      neg_one_mul, neg_neg, one_pow, one_mul, neg_one_smul]
  rw [h2]
  change 2 * ((2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) η x v +
      I * rotateForm I (extDeriv 𝓘(ℝ, E) (rotateForm (-I) η)) x v)) =
    extDeriv 𝓘(ℝ, E) η x v -
      I * -(rotateForm I (extDeriv 𝓘(ℝ, E) (rotateForm (-I) η)) x v)
  ring

/-- Property. On a function `f` the one-form `d^c f` is `v ↦ -df (i v)`. -/
theorem dc_function [IsManifold 𝓘(ℂ, E) ω X] (f : X → V) (x : X)
    (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) f x) (v : E) :
    dc (fun y => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (f y))
      x ![v] = -(mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x (I • v : E)) := by
  have h1 : scaleArguments I (fun y : X => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (f y)) = fun y : X =>
        ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (f y) := by
    funext y
    rfl
  rw [dc, h1]
  have h2 := extDeriv_constOfIsEmpty_apply f x hf ((-I) • v : E)
  have h3 : (fun i => (-I) • (![v] : Fin 1 → E) i) = ![(-I) • v] := by
    funext i
    fin_cases i
    rfl
  change (show E [⋀^Fin 1]→L[ℝ] V from extDeriv 𝓘(ℝ, E) (fun y : X =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace 𝓘(ℝ, E) y) (Fin 0) (f y)) x)
    (fun i => (-I) • (![v] : Fin 1 → E) i) = _
  rw [h3]
  refine h2.trans ?_
  rw [neg_smul]
  exact map_neg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) f x) (I • v : E)

/-- A form with scaled arguments, read in a chart: the charts change holomorphically. -/
theorem formInChartB_scaleArguments [IsManifold 𝓘(ℂ, E) ω X] (c : ℂ)
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] V) (x₀ : X) {z : E}
    (hz : z ∈ (extChartAt 𝓘(ℝ, E) x₀).target) :
    formInChartB 𝓘(ℝ, E) x₀ (scaleArguments c η) z =
      (formInChartB 𝓘(ℝ, E) x₀ η z).compContinuousLinearMap (c • ContinuousLinearMap.id ℝ E) := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  change (show E [⋀^Fin q]→L[ℝ] V from η _) (fun i => c • tangentCoordChange 𝓘(ℝ, E) x₀ _ _ (v i)) =
    (show E [⋀^Fin q]→L[ℝ] V from η _) (fun i => tangentCoordChange 𝓘(ℝ, E) x₀ _ _ (c • v i))
  rw [tangentCoordChange_real ((extChartAt 𝓘(ℝ, E) x₀).map_target hz) (mem_extChartAt_source _)]
  congr 1
  funext i
  exact (map_smul (tangentCoordChange 𝓘(ℂ, E) x₀ _ _) c (v i)).symm

/-- A smooth form with scaled arguments is smooth. -/
theorem isSmoothForm_scaleArguments [IsManifold 𝓘(ℂ, E) ω X] (c : ℂ)
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] V} (h : IsSmoothForm 𝓘(ℝ, E) η) :
    IsSmoothForm 𝓘(ℝ, E) (scaleArguments c η) := fun x₀ =>
  ((ContinuousAlternatingMap.compContinuousLinearMapCLM (𝕜 := ℝ) (F := V) (ι := Fin q)
    (c • ContinuousLinearMap.id ℝ E)).contDiff.comp_contDiffOn (h x₀)).congr fun _ hz =>
      formInChartB_scaleArguments c η x₀ hz

/-- Property. The square of `d^c` is zero on smooth forms. -/
theorem dc_dc [IsManifold 𝓘(ℂ, E) ω X] {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] V}
    (h : IsSmoothForm 𝓘(ℝ, E) η) : dc (dc η) = 0 := by
  have h1 : ∀ ζ : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] V,
      scaleArguments I (scaleArguments (-I) ζ) = ζ := fun ζ => by
    funext x
    refine ContinuousAlternatingMap.ext (M := E) fun v => ?_
    change (show E [⋀^Fin (q + 1)]→L[ℝ] V from ζ x) (fun i => (-I) • I • v i) =
      (show E [⋀^Fin (q + 1)]→L[ℝ] V from ζ x) v
    congr 1
    funext i
    rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
  rw [dc, dc, h1, Manifold.extDeriv_extDeriv (isSmoothForm_scaleArguments I h)]
  rfl

/-- Value. On the complex line `d d^c |z|² = 4 dx ∧ dy`: the sign is the one that makes `d d^c`
of a strictly plurisubharmonic function positive. -/
theorem extDeriv_dc_normSq (z : ℂ) :
    Manifold.extDeriv 𝓘(ℝ, ℂ) (dc fun z : ℂ => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace 𝓘(ℝ, ℂ) z) (Fin 0) (Complex.normSq z)) z ![(1 : ℂ), I] = 4 := by
  have hT : ∀ z v : ℂ, dc (fun z : ℂ => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace 𝓘(ℝ, ℂ) z) (Fin 0) (Complex.normSq z)) z ![v] =
      (0 : ℂ →L[ℝ] ℝ) v + ((2 : ℝ) • ((ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.imCLM) ∘L
        (ContinuousLinearMap.mul ℝ ℂ) ∘L (Complex.conjCLE : ℂ →L[ℝ] ℂ))) z v := by
    intro z v
    have hd : HasFDerivAt Complex.normSq
        (z.re • Complex.reCLM + z.re • Complex.reCLM +
          (z.im • Complex.imCLM + z.im • Complex.imCLM)) z :=
      (Complex.reCLM.hasFDerivAt.mul Complex.reCLM.hasFDerivAt).add
        (Complex.imCLM.hasFDerivAt.mul Complex.imCLM.hasFDerivAt)
    rw [dc_function _ z hd.differentiableAt.mdifferentiableAt v, mfderiv_eq_fderiv, hd.fderiv]
    change -(z.re * (I * v).re + z.re * (I * v).re + (z.im * (I * v).im + z.im * (I * v).im)) =
      0 + 2 * ((starRingEnd ℂ) z * v).im
    simp
    ring
  rw [extDeriv_apply_of_forall_apply_eq_add hT]
  simp
  norm_num

/-- Value. On the complex line the form `y dy` is closed, but `d^c (y dy) = -dx ∧ dy`. -/
theorem dc_im_mul_im (z : ℂ) :
    dc (fun z : ℂ => show TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 1]→L[ℝ] ℝ from
      ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (z.im • Complex.imCLM)) z
      ![(1 : ℂ), I] = -1 := by
  have hT : ∀ z v : ℂ, scaleArguments I (fun z : ℂ =>
      show TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 1]→L[ℝ] ℝ from
        ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (z.im • Complex.imCLM)) z ![v] =
      (0 : ℂ →L[ℝ] ℝ) v + (Complex.imCLM.smulRight Complex.reCLM) z v := by
    intro z v
    change z.im * (I * v).im = 0 + z.im * v.re
    simp
  have h2 : (fun i => (-I) • (![1, I] : Fin 2 → ℂ) i) = ![-I, 1] := by
    funext i
    fin_cases i <;> simp
  change (show ℂ [⋀^Fin 2]→L[ℝ] ℝ from Manifold.extDeriv 𝓘(ℝ, ℂ) (scaleArguments I (fun z : ℂ =>
      show TangentSpace 𝓘(ℝ, ℂ) z [⋀^Fin 1]→L[ℝ] ℝ from
        ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (z.im • Complex.imCLM))) z)
    (fun i => (-I) • (![1, I] : Fin 2 → ℂ) i) = -1
  rw [h2]
  refine (extDeriv_apply_of_forall_apply_eq_add hT z (-I) 1).trans ?_
  simp

end

end Published3
