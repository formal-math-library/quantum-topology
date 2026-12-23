import Canon.Lemmas.Manifold.SolidAngle
import Canon.Manifold.SolidAngle.Sanity
import Canon.Published3.ConfigurationSpace.GlobalAngularForm
import Mathlib.Analysis.Calculus.DifferentialForm.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Tests for the global angular form

* On a fibre it is the solid angle form, whose integral over the unit sphere is one.
* It does not change under positive multiples and rotations, and changes its sign under the
  antipodal map.
* Values on horizontal vectors.
* For a connection on a trivial bundle the form is the solid angle form of the fibre less the
  exterior derivative of the component of the connection in the direction of the vector, divided by
  `4π`.
-/

noncomputable section

namespace Published3.GlobalAngularFormSanity

open scoped Matrix Real

/-- Three-space. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (F : W [⋀^Fin 2]→L[ℝ] Space)
  (x ξ ξ' : Space) (v v' : W)

private theorem apply_eq : globalAngularForm F x ![(v, ξ), (v', ξ')] =
    Manifold.solidAngleForm x ![ξ, ξ'] - (4 * π * ‖x‖)⁻¹ * inner ℝ x (F ![v, v']) := by
  have h1 : (ContinuousLinearMap.snd ℝ W Space) ∘ ![(v, ξ), (v', ξ')] = ![ξ, ξ'] := by
    ext i : 1
    fin_cases i <;> rfl
  have h2 : (ContinuousLinearMap.fst ℝ W Space) ∘ ![(v, ξ), (v', ξ')] = ![v, v'] := by
    ext i : 1
    fin_cases i <;> rfl
  rw [← h1, ← h2]
  rfl

/-- On a fibre the form is the solid angle form. -/
theorem apply_vertical :
    globalAngularForm F x ![(0, ξ), (0, ξ')] = Manifold.solidAngleForm x ![ξ, ξ'] := by
  rw [apply_eq, F.map_eq_zero_of_eq ![0, 0] (i := 0) (j := 1) rfl (by decide)]
  simp

/-- At the zero vector, where there is no form, the value is zero. -/
theorem globalAngularForm_zero : globalAngularForm F 0 = 0 := by
  ext m
  simp [globalAngularForm, Manifold.solidAngleForm]

/-- The integral over the unit sphere of a fibre is one. -/
theorem integral_fibre : ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..2 * π,
    globalAngularForm F (Manifold.SolidAngleSanity.sphericalPoint θ φ)
      ![(0, Manifold.SolidAngleSanity.sphericalPolar θ φ),
        (0, Manifold.SolidAngleSanity.sphericalAzimuth θ φ)] = 1 := by
  simp only [apply_vertical, Manifold.SolidAngleSanity.integral_sphere.1]
  exact Manifold.SolidAngleSanity.integral_sphere.2

/-- If `v`, `v'` span a parallelogram with the curvature `e₀`, then the form is `-1/4π` at `e₀` and
at `2 e₀` on horizontal vectors, `1/4π` at `-e₀` and zero at `e₁`. -/
theorem apply_horizontal (h : F ![v, v'] = EuclideanSpace.single 0 1) :
    globalAngularForm F (EuclideanSpace.single 0 1) ![(v, 0), (v', 0)] = -(4 * π)⁻¹ ∧
    globalAngularForm F ((2 : ℝ) • EuclideanSpace.single 0 1) ![(v, 0), (v', 0)] = -(4 * π)⁻¹ ∧
    globalAngularForm F (-EuclideanSpace.single 0 1) ![(v, 0), (v', 0)] = (4 * π)⁻¹ ∧
    globalAngularForm F (EuclideanSpace.single 1 1) ![(v, 0), (v', 0)] = 0 := by
  have h0 : ∀ y : Space, Manifold.solidAngleForm y ![0, 0] = 0 := fun y =>
    (Manifold.solidAngleForm y).map_eq_zero_of_eq ![0, 0] (i := 0) (j := 1) rfl (by decide)
  simp only [apply_eq, h, h0]
  refine ⟨by simp, ?_, by simp, by simp [EuclideanSpace.inner_single_left]⟩
  simp [norm_smul, inner_smul_left]
  field_simp

/-- The form does not change under positive multiples. -/
theorem apply_smul {c : ℝ} (hc : 0 < c) : globalAngularForm F (c • x) ![(v, c • ξ), (v', c • ξ')] =
    globalAngularForm F x ![(v, ξ), (v', ξ')] := by
  rw [apply_eq, apply_eq, Manifold.SolidAngle.apply_smul x ξ ξ' hc, norm_smul, inner_smul_left,
    Real.norm_of_nonneg hc.le]
  congr 1
  simp
  field_simp

/-- The antipodal map changes the sign. -/
theorem apply_neg : globalAngularForm F (-x) ![(v, -ξ), (v', -ξ')] =
    -globalAngularForm F x ![(v, ξ), (v', ξ')] := by
  rw [apply_eq, apply_eq, Manifold.SolidAngle.apply_neg, norm_neg, inner_neg_left]
  ring

/-- The form does not depend on the frame: rotations preserve it. -/
theorem apply_rotation (φ : Space ≃ₗᵢ[ℝ] Space)
    (hφ : 0 < LinearMap.det (φ.toLinearEquiv : Space →ₗ[ℝ] Space)) :
    globalAngularForm
      ((φ.toContinuousLinearEquiv : Space →L[ℝ] Space).compContinuousAlternatingMap F)
      (φ x) ![(v, φ ξ), (v', φ ξ')] = globalAngularForm F x ![(v, ξ), (v', ξ')] := by
  rw [apply_eq, apply_eq, Manifold.SolidAngleSanity.apply_rotation x ξ ξ' φ hφ, φ.norm_map]
  congr 2
  exact φ.inner_map_map x _

section Connection

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The endomorphism of the vector `a` of three-space. -/
def rotate (a x : Space) : Space := WithLp.toLp 2 (a.ofLp ⨯₃ x.ofLp)

/-- The component of the connection `A` on the trivial bundle over `B` in the direction of the
vector, a one-form on the bundle without its zero section. -/
def axialComponent (A : B → B →L[ℝ] Space) (p : B × Space) : (B × Space) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ (B × Space) ℝ (0 : Fin 1)
    ((innerSL ℝ (‖p.2‖⁻¹ • p.2)).comp ((A p.1).comp (ContinuousLinearMap.fst ℝ B Space)))

private theorem hasFDerivAt_direction {x : Space} (hx : x ≠ 0) :
    ∃ L : Space →L[ℝ] Space, HasFDerivAt (fun z : Space => ‖z‖⁻¹ • z) L x ∧
      ∀ ξ, L ξ = ‖x‖⁻¹ • ξ - (inner ℝ x ξ / ‖x‖ ^ 3) • x := by
  have h0 : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hn : HasFDerivAt (fun z : Space => ‖z‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
    have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 h0.ne')
    simp only [Real.sqrt_sq (norm_nonneg _)] at h
    refine h.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
    field_simp
  refine ⟨_, ((hasDerivAt_inv h0.ne').comp_hasFDerivAt x hn).smul (hasFDerivAt_id x), fun ξ => ?_⟩
  simp [sub_eq_add_neg, ← neg_smul]
  congr 1
  field_simp

/-- **The transgression formula.** On the trivial bundle over `B`, with the connection `A` and the
covariant derivative `ξ + A v × x`, the form is the solid angle form of the fibre less the exterior
derivative of the component of `A` in the direction of the vector, divided by `4π`. -/
theorem eq_solidAngle_sub_extDeriv {A : B → B →L[ℝ] Space} {b : B} (hA : DifferentiableAt ℝ A b)
    {F : B [⋀^Fin 2]→L[ℝ] Space}
    (hF : ∀ v v', F ![v, v'] = fderiv ℝ A b v v' - fderiv ℝ A b v' v + rotate (A b v) (A b v'))
    {x : Space} (hx : x ≠ 0) (v v' : B) (ξ ξ' : Space) :
    globalAngularForm F x ![(v, ξ + rotate (A b v) x), (v', ξ' + rotate (A b v') x)] =
      Manifold.solidAngleForm x ![ξ, ξ'] -
        (4 * π)⁻¹ * extDeriv (axialComponent A) (b, x) ![(v, ξ), (v', ξ')] := by
  obtain ⟨L, hL, hLξ⟩ := hasFDerivAt_direction hx
  have hd : ∀ w : B × Space, HasFDerivAt (fun p : B × Space => axialComponent A p ![w])
      ((innerSL ℝ (‖x‖⁻¹ • x)).comp (((ContinuousLinearMap.apply ℝ Space w.1).comp
        (fderiv ℝ A b)).comp (ContinuousLinearMap.fst ℝ B Space)) +
        ((innerSL ℝ (A b w.1)).comp L).comp (ContinuousLinearMap.snd ℝ B Space)) (b, x) := by
    intro w
    have h1 : HasFDerivAt (fun p : B × Space => ‖p.2‖⁻¹ • p.2)
        (L.comp (ContinuousLinearMap.snd ℝ B Space)) (b, x) :=
      HasFDerivAt.comp (b, x) (f := Prod.snd) hL hasFDerivAt_snd
    have h2 : HasFDerivAt (fun p : B × Space => A p.1 w.1)
        (((ContinuousLinearMap.apply ℝ Space w.1).comp (fderiv ℝ A b)).comp
          (ContinuousLinearMap.fst ℝ B Space)) (b, x) :=
      HasFDerivAt.comp (b, x) (f := Prod.fst)
        (((ContinuousLinearMap.apply ℝ Space w.1).hasFDerivAt).comp b hA.hasFDerivAt)
        hasFDerivAt_fst
    refine (h1.inner ℝ h2).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp [fderivInnerCLM_apply, real_inner_comm, inner_smul_left]
  have hdiff : DifferentiableAt ℝ (axialComponent A) (b, x) := by
    refine (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := B × Space) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.differentiable.differentiableAt.comp (b, x)
      (DifferentiableAt.clm_comp ?_ (DifferentiableAt.clm_comp ?_ (differentiableAt_const _)))
    · exact (innerSL ℝ (E := Space)).differentiableAt.comp (b, x)
        (DifferentiableAt.comp (b, x) (f := Prod.snd) hL.differentiableAt differentiableAt_snd)
    · exact hA.comp (b, x) differentiableAt_fst
  have hr : ∀ w w' : B × Space, (0 : Fin 2).removeNth ![w, w'] = ![w'] ∧
      (1 : Fin 2).removeNth ![w, w'] = ![w] := fun w w' =>
    ⟨funext fun j => by fin_cases j; rfl, funext fun j => by fin_cases j; rfl⟩
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
  have h0 : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  rw [extDeriv_apply hdiff, Fin.sum_univ_two, (hr _ _).1, (hr _ _).2, (hd _).fderiv,
    (hd _).fderiv, apply_eq, hF, Manifold.SolidAngle.apply_eq_det, Manifold.SolidAngle.apply_eq_det]
  simp [hLξ, rotate, Matrix.det_fin_three, PiLp.inner_apply, Fin.sum_univ_three, crossProduct]
  field_simp
  rw [hn]
  ring

end Connection

end Published3.GlobalAngularFormSanity

end
