/-
Tests of the Levi form.
-/
import Canon.Published2.LeviForm
import Canon.Lemmas.Links2.LeviForm
import Canon.Lemmas.Links2.LeviForm.Flat
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

namespace Published2.LeviFormTest

open scoped Manifold ContDiff InnerProductSpace Laplacian

noncomputable section

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Multiplication by `i` on the tangent spaces of a complex vector space. -/
def mulI : ∀ x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x :=
  fun _ => (Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ

/-- For a holomorphic function `f` the form `dᶜ (Re f)` is `d (Im f)`. -/
theorem conjugateDifferential_re {f : E → ℂ} {x : E} (hf : DifferentiableAt ℂ f x) (v : E) :
    conjugateDifferential (M := E) mulI (fun y => (f y).re) x ![v] =
      fderiv ℝ (fun y => (f y).im) x v := by
  have hr := hf.hasFDerivAt.restrictScalars ℝ
  have h1 := (Complex.reCLM.hasFDerivAt.comp x hr).fderiv
  have h2 := (Complex.imCLM.hasFDerivAt.comp x hr).fderiv
  refine (congrArg (fun L : E →L[ℝ] ℝ => -L (Complex.I • v)) (mfderiv_eq_fderiv.trans h1)).trans
    (Eq.trans ?_ (congrArg (fun L : E →L[ℝ] ℝ => L v) h2).symm)
  simp

/-- On a complex vector space the Levi form of `u` is `v ↦ D²u (v, v) + D²u (i v, i v)`. -/
theorem leviForm_flat {u : E → ℝ} {x : E} (hu : ContDiffAt ℝ 2 u x) (v : E) :
    leviForm (M := E) mulI u x v =
      fderiv ℝ (fderiv ℝ u) x v v + fderiv ℝ (fderiv ℝ u) x (Complex.I • v) (Complex.I • v) := by
  refine (Manifold.extDeriv_neg_fderiv_comp
    ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ) hu v (Complex.I • v)).trans ?_
  change fderiv ℝ (fderiv ℝ u) x (Complex.I • v) (Complex.I • v) -
    fderiv ℝ (fderiv ℝ u) x v (Complex.I • Complex.I • v) = _
  rw [smul_smul, Complex.I_mul_I]
  simp [add_comm]

/-- The real part of a holomorphic function has Levi form zero. -/
theorem leviForm_re {f : E → ℂ} (hf : ContDiff ℂ 2 f) (x v : E) :
    leviForm (M := E) mulI (fun y => (f y).re) x v = 0 := by
  have hr : ContDiff ℝ 2 f := hf.restrict_scalars ℝ
  have hu : ContDiff ℝ 2 fun y => (f y).re := Complex.reCLM.contDiff.comp hr
  rw [leviForm_flat hu.contDiffAt]
  have h0 : ∀ y, fderiv ℝ f y = (fderiv ℂ f y).restrictScalars ℝ := fun y =>
    ((hf.differentiable (by simp) y).hasFDerivAt.restrictScalars ℝ).fderiv
  have h1 : ∀ w : E,
      (fun y => fderiv ℝ (fun y => (f y).re) y w) = fun y => (fderiv ℂ f y w).re := by
    intro w
    funext y
    have h := (Complex.reCLM.hasFDerivAt.comp y (hr.differentiable (by simp) y).hasFDerivAt).fderiv
    refine (congrArg (fun L : E →L[ℝ] ℝ => L w) h).trans ?_
    simp [h0]
  have h2 : DifferentiableAt ℂ (fderiv ℂ f) x :=
    (hf.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have h3 : DifferentiableAt ℝ (fderiv ℝ fun y => (f y).re) x :=
    (hu.contDiffAt.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have h4 : ∀ a b : E, fderiv ℝ (fderiv ℝ fun y => (f y).re) x a b =
      (fderiv ℂ (fderiv ℂ f) x a b).re := by
    intro a b
    have e1 : fderiv ℝ (fderiv ℝ fun y => (f y).re) x a b =
        fderiv ℝ (fun y => fderiv ℝ (fun y => (f y).re) y b) x a := by
      rw [fderiv_clm_apply h3 (differentiableAt_const _)]
      simp
    have e2 : HasFDerivAt (fun y => fderiv ℂ f y b) ((fderiv ℂ (fderiv ℂ f) x).flip b) x := by
      have h := h2.hasFDerivAt.clm_apply (hasFDerivAt_const b x)
      simpa using h
    have e3 := Complex.reCLM.hasFDerivAt.comp x (e2.restrictScalars ℝ)
    rw [e1, h1]
    exact congrArg (fun L : E →L[ℝ] ℝ => L a) e3.fderiv
  rw [h4, h4]
  simp [← mul_assoc]

end Flat

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The Levi form of `‖z‖²` on a complex inner product space is `4 ‖v‖²`: the function is strictly
plurisubharmonic. -/
theorem leviForm_normSq (x v : E) :
    leviForm (M := E) mulI (fun y => ‖y‖ ^ 2) x v = 4 * ‖v‖ ^ 2 := by
  let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
  have hu : ContDiff ℝ 2 fun y : E => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  have h1 : fderiv ℝ (fun y : E => ‖y‖ ^ 2) = fun y => 2 • innerSL ℝ y := by
    funext y
    exact (hasStrictFDerivAt_norm_sq y).hasFDerivAt.fderiv
  have h2 : fderiv ℝ (fderiv ℝ fun y : E => ‖y‖ ^ 2) x = 2 • innerSL ℝ := by
    rw [h1]
    exact ((innerSL ℝ).hasFDerivAt.const_smul 2).fderiv
  rw [leviForm_flat hu.contDiffAt, h2]
  have h3 : ∀ w : E, (2 • innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) w w = 2 * ‖w‖ ^ 2 := by
    intro w
    change 2 • ⟪w, w⟫_ℝ = _
    rw [real_inner_self_eq_norm_sq, nsmul_eq_mul, Nat.cast_ofNat]
  rw [h3, h3, norm_smul, Complex.norm_I, one_mul]
  ring

end Inner

/-- On the complex plane the Levi form is the Laplacian times `|v|²`. -/
theorem leviForm_complexPlane {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) (v : ℂ) :
    leviForm (M := ℂ) mulI u z v = ‖v‖ ^ 2 * Δ u z := by
  rw [leviForm_flat hu, InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  set B := fderiv ℝ (fderiv ℝ u) z with hB
  have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
    simp [Complex.re_add_im]
  have hiv : Complex.I * v = v.re • Complex.I - v.im • (1 : ℂ) := by
    apply Complex.ext <;> simp
  rw [hiv]
  nth_rw 1 2 [hv]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  ring

/-- On the complex plane `dᶜ x` is `dy`. -/
theorem conjugateDifferential_complexPlane (z v : ℂ) :
    conjugateDifferential (M := ℂ)
      (fun _ => (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ) Complex.re z ![v] =
      v.im := by
  refine (conjugateDifferential_re (f := id) differentiableAt_id v).trans ?_
  exact congrArg (fun L : ℂ →L[ℝ] ℝ => L v) Complex.imCLM.fderiv

/-- On the complex plane the Levi form of `|z|²` is `4` on the vector `1`. -/
theorem leviForm_normSq_one (z : ℂ) :
    leviForm (M := ℂ) (fun _ => (Complex.I • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ)
      (fun w => ‖w‖ ^ 2) z (1 : ℂ) = 4 := by
  refine (leviForm_normSq z (1 : ℂ)).trans ?_
  simp

/-- On a manifold the Levi form of `u` on a vector field `X` is
`X (X u) + JX (JX u) + (J [X, JX]) u`. -/
theorem leviForm_vectorField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) ∞ M] {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
    (hJ : IsAlmostComplexStructure J) {u : M → ℝ} (hu : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ u)
    {X : ∀ x : M, TangentSpace 𝓘(ℝ, E) x}
    (hX : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M))
    (x : M) :
    leviForm J u x (X x) =
      mvfderiv 𝓘(ℝ, E) (fun y => mvfderiv 𝓘(ℝ, E) u y (X y)) x (X x) +
      mvfderiv 𝓘(ℝ, E) (fun y => mvfderiv 𝓘(ℝ, E) u y (J y (X y))) x (J x (X x)) +
      mvfderiv 𝓘(ℝ, E) u x
        (J x (VectorField.mlieBracket 𝓘(ℝ, E) X (fun y => J y (X y)) x)) :=
  Published2.leviForm_vectorField hJ hu hX x

end

end Published2.LeviFormTest
