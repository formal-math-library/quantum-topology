/-
Tests for conformal changes of a metric.
-/
import Canon.Lemmas.Links3.Riemannian.ConformalChange
import Canon.Lemmas.Links3.Riemannian.FlatCoordinate
import Canon.Published3.Riemannian.ConformalChange
import Canon.Riemannian.Witnesses

/-!
# Tests for conformal changes of a metric

* `e^{2φ} g` is a metric with the angles of `g`; two changes compose by adding their functions.
* Its Christoffel symbols and its curvature tensor, by the formulas of Besse's Theorem 1.159.
* The symmetric tensor of the change and its endomorphism correspond to each other.
* Upper half-space: for the flat metric and `φ = -log t` the tensor is half the new metric, and the
  new metric has the sectional curvature `-1`.
* Inversion: for the flat metric and `φ = -log ‖y‖²` the tensor vanishes, and the new metric is
  flat.
-/

namespace Published3.Riemannian

open Set
open scoped ContDiff RealInnerProductSpace
open _root_.Riemannian (IsMetricOn christoffel curvature sectionalCurvature)

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E} {φ ψ : E → ℝ}

omit [FiniteDimensional ℝ E] in
/-- A conformal change of a metric is a metric. -/
theorem conformalMetric_isMetricOn (hg : IsMetricOn g U) (hφ : ContDiffOn ℝ ∞ φ U) :
    IsMetricOn (conformalMetric g φ) U :=
  isMetricOn_conformalMetric hg hφ

omit [FiniteDimensional ℝ E] in
/-- Conformal changes keep the angle between two vectors. -/
theorem conformalMetric_angle (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ : E → ℝ) (y u v : E) :
    conformalMetric g φ y u v / √(conformalMetric g φ y u u * conformalMetric g φ y v v) =
      g y u v / √(g y u u * g y v v) := by
  have h : conformalMetric g φ y u u * conformalMetric g φ y v v =
      Real.exp (2 * φ y) ^ 2 * (g y u u * g y v v) := by
    simp
    ring
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (Real.exp_pos _).le, conformalMetric_apply,
    mul_div_mul_left _ _ (Real.exp_ne_zero _)]

omit [FiniteDimensional ℝ E] in
/-- Two conformal changes compose by adding their functions. -/
theorem conformalMetric_conformalMetric (g : E → E →L[ℝ] E →L[ℝ] ℝ) (φ ψ : E → ℝ) :
    conformalMetric (conformalMetric g φ) ψ = conformalMetric g fun z => φ z + ψ z := by
  ext z u v
  simp only [conformalMetric_apply]
  rw [mul_add, Real.exp_add]
  ring

/-- The Levi-Civita connection of `e^{2φ} g` (Besse, Theorem 1.159 a). -/
theorem conformalMetric_christoffel (hg : IsMetricOn g U) (hy : y ∈ U)
    (hφ : DifferentiableAt ℝ φ y) (u v : E) :
    christoffel (conformalMetric g φ) y u v = christoffel g y u v + fderiv ℝ φ y u • v
      + fderiv ℝ φ y v • u - g y u v • gradient g φ y :=
  christoffel_conformalMetric hg hy hφ u v

/-- The curvature tensor of `e^{2φ} g` with all indices lowered is `e^{2φ}` times that of `g` minus
the Kulkarni–Nomizu product of `g` with the tensor of the change (Besse, Theorem 1.159 b). -/
theorem conformalMetric_curvature (hg : IsMetricOn g U) (hy : y ∈ U) (hφ : ContDiffOn ℝ 2 φ U)
    (u v w t : E) :
    conformalMetric g φ y (curvature (conformalMetric g φ) y u v w) t =
      Real.exp (2 * φ y) * (g y (curvature g y u v w) t
        - (g y u t * conformalTensor g φ y v w + g y v w * conformalTensor g φ y u t
          - g y v t * conformalTensor g φ y u w - g y u w * conformalTensor g φ y v t)) := by
  have h := metric_conformalEndomorphism hg hy (hφ.contDiffAt (hg.isOpen.mem_nhds hy))
  rw [curvature_conformalMetric hg hy hφ, conformalMetric_apply]
  simp [h]
  ring

omit [FiniteDimensional ℝ E] in
/-- The tensor of a conformal change is symmetric. -/
theorem conformalTensor_symm (hg : IsMetricOn g U) (hφ : ContDiffAt ℝ 2 φ y) (u v : E) :
    conformalTensor g φ y u v = conformalTensor g φ y v u := by
  rw [conformalTensor, conformalTensor, hessian, hessian,
    _root_.Riemannian.christoffel_comm hg.symm y u v, (hφ.isSymmSndFDerivAt (by simp)).eq u v,
    hg.symm y u v]
  ring

/-- The endomorphism of a conformal change is its tensor with one index raised. -/
theorem conformalEndomorphism_lowered (hg : IsMetricOn g U) (hy : y ∈ U) (hφ : ContDiffAt ℝ 2 φ y)
    (u v : E) : g y (conformalEndomorphism g φ y u) v = conformalTensor g φ y u v :=
  metric_conformalEndomorphism hg hy hφ u v

omit [FiniteDimensional ℝ E] in
/-- Multiplying the metric by a positive constant changes no curvature: the tensor vanishes. -/
theorem conformalTensor_const (g : E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ) (y u v : E) :
    conformalTensor g (fun _ => c) y u v = 0 := by
  simp [conformalTensor, hessian, gradient_eq_inverse]

end General

section Flat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The flat metric is a metric on every open set. -/
theorem isMetricOn_flat {U : Set E} (hU : IsOpen U) :
    IsMetricOn (fun _ : E => innerSL ℝ) U where
  isOpen := hU
  contDiffOn := contDiffOn_const
  symm _ u v := real_inner_comm v u
  pos _ _ _ hu := real_inner_self_pos.2 hu

omit [FiniteDimensional ℝ E] in
/-- The Hessian of a function for the flat metric. -/
theorem hessian_flat (f : E → ℝ) (y u v : E) :
    hessian (fun _ => innerSL ℝ) f y u v = fderiv ℝ (fderiv ℝ f) y u v := by
  rw [hessian, _root_.Riemannian.Constant.christoffel_eq_zero, map_zero, sub_zero]

/-- The gradient for the flat metric is a vector that represents the differential. -/
theorem gradient_flat {f : E → ℝ} {y a : E} (ha : ∀ w, fderiv ℝ f y w = ⟪a, w⟫) :
    gradient (fun _ => innerSL ℝ) f y = a :=
  ext_inner_right ℝ fun w =>
    (metric_gradient_apply (φ := f) (isMetricOn_flat isOpen_univ) (mem_univ y) w).trans (ha w)

/-- Upper half-space `t > 0`, `t` the component along the unit vector `e`: for the flat metric and
`φ = -log t` the tensor of the conformal change is half the new metric. -/
theorem conformalTensor_halfSpace {e y : E} (he : ‖e‖ = 1) (hy : 0 < ⟪e, y⟫) (u v : E) :
    conformalTensor (fun _ => innerSL ℝ) (fun z => -Real.log ⟪e, z⟫) y u v =
      1 / 2 * conformalMetric (fun _ => innerSL ℝ) (fun z => -Real.log ⟪e, z⟫) y u v := by
  have h1 : ∀ z, 0 < ⟪e, z⟫ → HasFDerivAt (fun z => -Real.log ⟪e, z⟫)
      (-(⟪e, z⟫⁻¹ • innerSL ℝ e)) z := fun z hz =>
    ((innerSL ℝ e).hasFDerivAt.log hz.ne').neg
  have h2 : fderiv ℝ (fun z => -Real.log ⟪e, z⟫) =ᶠ[nhds y] fun z => -(⟪e, z⟫⁻¹ • innerSL ℝ e) :=
    ((innerSL ℝ e).continuous.continuousAt.eventually (lt_mem_nhds hy)).mono fun z hz =>
      (h1 z hz).fderiv
  have h3 : HasFDerivAt (fun z => ⟪e, z⟫⁻¹) (-(⟪e, y⟫ ^ 2)⁻¹ • innerSL ℝ e) y :=
    (hasDerivAt_inv hy.ne').comp_hasFDerivAt y (innerSL ℝ e).hasFDerivAt
  have h4 : fderiv ℝ (fun z => -(⟪e, z⟫⁻¹ • innerSL ℝ e)) y = _ :=
    (h3.smul_const (innerSL ℝ e)).neg.fderiv
  have h5 : gradient (fun _ => innerSL ℝ) (fun z => -Real.log ⟪e, z⟫) y = -(⟪e, y⟫⁻¹ • e) :=
    gradient_flat fun w => by simp [(h1 y hy).fderiv, inner_smul_left]
  have h6 : Real.exp (2 * -Real.log ⟪e, y⟫) = (⟪e, y⟫ ^ 2)⁻¹ := by
    rw [mul_neg, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hy, sq]
  rw [conformalTensor, hessian_flat, h5, h2.fderiv_eq, h4, (h1 y hy).fderiv, conformalMetric_apply,
    h6]
  have h7 : innerSL ℝ e e = 1 := (real_inner_self_eq_norm_sq e).trans (by rw [he, one_pow])
  simp [h7]
  field_simp
  ring

/-- Upper half-space with the metric `t⁻² ⟨u, v⟩`, a conformal change of the flat one, has the
sectional curvature `-1`. -/
theorem sectionalCurvature_halfSpace {e y : E} (he : ‖e‖ = 1) (hy : 0 < ⟪e, y⟫) {u v : E}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (conformalMetric (fun _ => innerSL ℝ) fun z => -Real.log ⟪e, z⟫) y u v =
      -1 := by
  have hU : IsOpen {z : E | 0 < ⟪e, z⟫} := isOpen_lt continuous_const (innerSL ℝ e).continuous
  have hφ : ContDiffOn ℝ 2 (fun z => -Real.log ⟪e, z⟫) {z : E | 0 < ⟪e, z⟫} := fun z hz =>
    (((innerSL ℝ e).contDiff.contDiffAt.log hz.ne').neg).contDiffWithinAt
  have h := conformalMetric_curvature (isMetricOn_flat hU) hy hφ u v u v
  rw [sectionalCurvature, h, _root_.Riemannian.Constant.curvature_eq_zero]
  simp only [conformalTensor_halfSpace he hy, conformalMetric_apply, map_zero, zero_apply]
  have hs : innerSL ℝ v u = innerSL ℝ u v := real_inner_comm u v
  have hg := _root_.Riemannian.gram_pos (innerSL ℝ) (fun a b => real_inner_comm b a)
    (fun a ha => real_inner_self_pos.2 ha) huv
  have hp := Real.exp_pos (2 * -Real.log ⟪e, y⟫)
  rw [hs, div_eq_iff (by nlinarith [mul_pos (mul_pos hp hp) hg])]
  ring

/-- Inversion `z ↦ z / ‖z‖²` pulls the flat metric back to `‖z‖⁻⁴ ⟨u, v⟩`, its conformal change by
`φ = -log ‖z‖²`: the tensor of this change vanishes. -/
theorem conformalTensor_inversion {y : E} (hy : y ≠ 0) (u v : E) :
    conformalTensor (fun _ => innerSL ℝ) (fun z => -Real.log (‖z‖ ^ 2)) y u v = 0 := by
  have hN : ∀ z : E, z ≠ 0 → 0 < ‖z‖ ^ 2 := fun z hz => by positivity
  have h1 : ∀ z : E, z ≠ 0 → HasFDerivAt (fun z => -Real.log (‖z‖ ^ 2))
      (-((‖z‖ ^ 2)⁻¹ • (2 • innerSL ℝ z))) z := fun z hz =>
    ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.log (hN z hz).ne').neg
  have h2 : fderiv ℝ (fun z : E => -Real.log (‖z‖ ^ 2)) =ᶠ[nhds y]
      fun z => -((‖z‖ ^ 2)⁻¹ • (2 • innerSL ℝ z)) :=
    (isOpen_ne.eventually_mem hy).mono fun z hz => (h1 z hz).fderiv
  have h3 : HasFDerivAt (fun z : E => (‖z‖ ^ 2)⁻¹) (-((‖y‖ ^ 2) ^ 2)⁻¹ • (2 • innerSL ℝ y)) y :=
    HasDerivAt.comp_hasFDerivAt (h₂ := fun r : ℝ => r⁻¹) y (hasDerivAt_inv (hN y hy).ne')
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt
  have h4 : fderiv ℝ (fun z : E => -((‖z‖ ^ 2)⁻¹ • (2 • innerSL ℝ z))) y = _ :=
    (h3.smul ((innerSL ℝ).hasFDerivAt.const_smul (2 : ℕ))).neg.fderiv
  have h5 : gradient (fun _ => innerSL ℝ) (fun z : E => -Real.log (‖z‖ ^ 2)) y =
      -((‖y‖ ^ 2)⁻¹ • (2 : ℝ) • y) :=
    gradient_flat fun w => by
      rw [(h1 y hy).fderiv]
      simp [inner_smul_left]
  rw [conformalTensor, hessian_flat, h5, h2.fderiv_eq, h4, (h1 y hy).fderiv]
  have h6 : ∀ a b : E, innerSL ℝ a b = ⟪a, b⟫ := fun _ _ => rfl
  have h7 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  simp [h6, inner_smul_right]
  field_simp
  ring

end Flat

section Plane

/-- The metric `e^{2x} (dx² + dy²)` on the plane, as a conformal change of the flat one. -/
theorem conformalMetric_plane (z u v : EuclideanSpace ℝ (Fin 2)) :
    conformalMetric (fun _ => innerSL ℝ) (fun z => z 0) z u v =
      Real.exp (z 0) ^ 2 * (u 0 * v 0 + u 1 * v 1) := by
  rw [conformalMetric_apply, two_mul, Real.exp_add, sq, flat_plane_apply]

/-- The tensor of the change from `dx² + dy²` to `e^{2x} (dx² + dy²)` is `½ (dy² − dx²)`. -/
theorem conformalTensor_plane (z u v : EuclideanSpace ℝ (Fin 2)) :
    conformalTensor (fun _ => innerSL ℝ) (fun z => z 0) z u v = (u 1 * v 1 - u 0 * v 0) / 2 := by
  rw [conformalTensor, hessian_coordinate, gradient_coordinate, fderiv_coordinate,
    flat_plane_apply, flat_plane_apply]
  simp
  ring

/-- The endomorphism of the change from `dx² + dy²` to `e^{2x} (dx² + dy²)` has the eigenvalues
`-1/2` and `1/2`. -/
theorem conformalEndomorphism_plane (z u : EuclideanSpace ℝ (Fin 2)) :
    conformalEndomorphism (fun _ => innerSL ℝ) (fun z => z 0) z u = !₂[-(u 0 / 2), u 1 / 2] := by
  rw [conformalEndomorphism, hessianEndomorphism_coordinate, gradient_coordinate,
    fderiv_coordinate, flat_plane_apply]
  ext i
  fin_cases i <;> simp <;> ring

end Plane

end Published3.Riemannian
