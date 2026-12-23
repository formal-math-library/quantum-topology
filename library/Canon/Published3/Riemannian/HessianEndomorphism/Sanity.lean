/-
Tests for the Hessian of a function as an endomorphism.
-/
import Canon.Lemmas.Links3.Riemannian.ConformalChange
import Canon.Published3.Riemannian.HessianEndomorphism
import Canon.Riemannian.Witnesses

/-!
# Tests for the Hessian as an endomorphism

* Lowering its index gives the Hessian as a bilinear form; it is self-adjoint.
* For the flat metric it is the derivative of the gradient.
* In hyperbolic space the function `eʳ` gives `eʳ` times the identity; half the square of the
  distance from the axis of flat space gives the orthogonal projection along the axis.
-/

namespace Published3.Riemannian

open _root_.Riemannian (IsMetricOn warpedMetric warpedMetric_apply E3 coord)

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E} {f : E → ℝ}

/-- Lowering the index gives the Hessian as a bilinear form: `g (∇_u grad f, v) = ∇²f (u, v)`. -/
theorem hessianEndomorphism_lowered (hg : IsMetricOn g U) (hy : y ∈ U) (hf : ContDiffAt ℝ 2 f y)
    (u v : E) : g y (hessianEndomorphism g f y u) v = hessian g f y u v :=
  metric_hessianEndomorphism hg hy hf u v

/-- The endomorphism is self-adjoint for the metric. -/
theorem hessianEndomorphism_selfAdjoint (hg : IsMetricOn g U) (hy : y ∈ U)
    (hf : ContDiffAt ℝ 2 f y) (u v : E) :
    g y (hessianEndomorphism g f y u) v = g y u (hessianEndomorphism g f y v) := by
  rw [hg.symm y u, metric_hessianEndomorphism hg hy hf, metric_hessianEndomorphism hg hy hf,
    hessian, hessian, _root_.Riemannian.christoffel_comm hg.symm y u v,
    (hf.isSymmSndFDerivAt (by simp)).eq u v]

omit [FiniteDimensional ℝ E] in
/-- For a constant metric the endomorphism is the derivative of the gradient. -/
theorem hessianEndomorphism_const_metric (B : E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (y u : E) :
    hessianEndomorphism (fun _ => B) f y u = fderiv ℝ (gradient (fun _ => B) f) y u := by
  rw [hessianEndomorphism, _root_.Riemannian.Constant.christoffel_eq_zero, add_zero]

end General

/-- The endomorphism of a function `F` of `r` alone, for the metric `dr² + f(r)² dμ² + h(r)² dλ²`:
it is diagonal, with the entries `F''`, `F' f' / f` and `F' h' / h`. -/
theorem hessianEndomorphism_warped {f h F : ℝ → ℝ} {y : E3} (hf : DifferentiableAt ℝ f (y 0))
    (hh : DifferentiableAt ℝ h (y 0)) (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0)
    (hF : ContDiffAt ℝ 2 F (y 0)) (u : E3) :
    hessianEndomorphism (warpedMetric f h) (fun z => F (z 0)) y u =
      !₂[deriv (deriv F) (y 0) * u 0, deriv F (y 0) * deriv f (y 0) / f (y 0) * u 1,
        deriv F (y 0) * deriv h (y 0) / h (y 0) * u 2] := by
  have hc : ∀ z : E3, HasFDerivAt (fun z : E3 => z 0) (coord 0) z := fun z => (coord 0).hasFDerivAt
  have hy0 : ContinuousAt (fun z : E3 => z 0) y := (hc y).continuousAt
  have h1 : gradient (warpedMetric f h) (fun z => F (z 0)) =ᶠ[nhds y]
      fun z => deriv F (z 0) • EuclideanSpace.single 0 1 := by
    filter_upwards [hy0.eventually (hF.eventually (by simp)),
      hy0.eventually (hf.continuousAt.eventually_ne hf0),
      hy0.eventually (hh.continuousAt.eventually_ne hh0)] with z hz hfz hhz
    have hd : fderiv ℝ (fun z : E3 => F (z 0)) z = deriv F (z 0) • coord 0 :=
      ((hz.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z (hc z)).fderiv
    rw [gradient_eq_inverse, hd, _root_.Riemannian.inverse_warpedMetric hfz hhz,
      _root_.Riemannian.warpedInverse_apply]
    ext i
    fin_cases i <;> simp
  have h2 : HasDerivAt (deriv F) (deriv (deriv F) (y 0)) (y 0) :=
    (_root_.Riemannian.differentiableAt_deriv_of_contDiffAt hF).hasDerivAt
  have h3 : HasFDerivAt (fun z : E3 => deriv F (z 0)) (deriv (deriv F) (y 0) • coord 0) y :=
    HasDerivAt.comp_hasFDerivAt (h₂ := deriv F) y h2 (hc y)
  rw [hessianEndomorphism, h1.fderiv_eq, h1.self_of_nhds, (h3.smul_const _).fderiv,
    _root_.Riemannian.Warped.christoffel_eq hf hh hf0 hh0, _root_.Riemannian.warpedChristoffel]
  ext i
  fin_cases i <;> simp <;> ring

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the function `eʳ` gives `eʳ` times the
identity. -/
theorem hessianEndomorphism_hyperbolic (y u : E3) :
    hessianEndomorphism (warpedMetric Real.exp Real.exp) (fun z => Real.exp (z 0)) y u =
      Real.exp (y 0) • u := by
  rw [hessianEndomorphism_warped Real.differentiableAt_exp Real.differentiableAt_exp
    (Real.exp_ne_zero _) (Real.exp_ne_zero _) Real.contDiff_exp.contDiffAt]
  ext i
  fin_cases i <;> simp

/-- Half the square of the distance from the axis, in cylindrical coordinates `dr² + r² dμ² + dλ²`
of flat space, gives the projection along the axis. -/
theorem hessianEndomorphism_cylindrical {y : E3} (hy : y 0 ≠ 0) (u : E3) :
    hessianEndomorphism (warpedMetric (fun r => r) fun _ => 1) (fun z => z 0 ^ 2 / 2) y u =
      !₂[u 0, u 1, 0] := by
  have hF : deriv (fun r : ℝ => r ^ 2 / 2) = fun r => r := by
    funext r
    simp
  rw [hessianEndomorphism_warped (f := fun r => r) (h := fun _ => 1) (F := fun r => r ^ 2 / 2)
    differentiableAt_id (differentiableAt_const _) hy one_ne_zero (by fun_prop), hF]
  simp [hy]

end Published3.Riemannian
