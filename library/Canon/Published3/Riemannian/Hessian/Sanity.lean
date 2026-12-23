/-
Tests for the Hessian of a function.
-/
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Canon.Published3.Riemannian.Hessian
import Canon.Riemannian.Witnesses

/-!
# Tests for the Hessian

* It is symmetric, obeys the product rule, and for a constant metric it is the second derivative.
* Along a geodesic it is the second derivative of the function: `(f ∘ c)'' = ∇²f (c', c')`.
* It does not depend on the coordinates.
* For `dr² + f(r)² dμ² + h(r)² dλ²` and a function of `r` alone it is a sum of three terms.  In the
  plane and in space half the square of the distance from the axis has the Hessian `dr² + r² dμ²`;
  in hyperbolic space the function `eʳ` has the Hessian `eʳ g`.
-/

namespace Published3.Riemannian

open Filter Topology
open _root_.Riemannian (christoffel warpedMetric warpedMetric_apply IsMetricOn PullsBackNear)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {f h : E → ℝ} {y : E}

/-- The Hessian of a twice continuously differentiable function is symmetric. -/
theorem hessian_symm (hg : ∀ z u v, g z u v = g z v u) (hf : ContDiffAt ℝ 2 f y) (u v : E) :
    hessian g f y u v = hessian g f y v u := by
  rw [hessian, hessian, _root_.Riemannian.LeviCivita.christoffel_symm hg y u v,
    (hf.isSymmSndFDerivAt (by simp)).eq u v]

/-- For a constant metric the Hessian is the second derivative. -/
theorem hessian_const_metric (B : E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (y u v : E) :
    hessian (fun _ => B) f y u v = fderiv ℝ (fderiv ℝ f) y u v := by
  rw [hessian, _root_.Riemannian.Constant.christoffel_eq_zero, map_zero, sub_zero]

/-- At a critical point of the function the Hessian is the second derivative, for every metric. -/
theorem hessian_of_isCritical (hf : fderiv ℝ f y = 0) (u v : E) :
    hessian g f y u v = fderiv ℝ (fderiv ℝ f) y u v := by
  simp [hessian, hf]

/-- The second derivative of a function along a geodesic is its Hessian on the velocity. -/
theorem deriv_deriv_comp_geodesic {c c' : ℝ → E} {t : ℝ} (hc : ∀ᶠ s in 𝓝 t, HasDerivAt c (c' s) s)
    (hc' : HasDerivAt c' (-christoffel g (c t) (c' t) (c' t)) t) (hf : ContDiffAt ℝ 2 f (c t)) :
    deriv (deriv fun s => f (c s)) t = hessian g f (c t) (c' t) (c' t) := by
  have hct : ContinuousAt c t := hc.self_of_nhds.continuousAt
  have h1 : (deriv fun s => f (c s)) =ᶠ[𝓝 t] fun s => fderiv ℝ f (c s) (c' s) := by
    filter_upwards [hc, hct.eventually (hf.eventually (by simp))] with s hs hfs
    exact ((hfs.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hs).deriv
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) (c t)) (c t) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h3 : deriv (fun s => fderiv ℝ f (c s) (c' s)) t = _ :=
    ((h2.comp_hasDerivAt t hc.self_of_nhds).clm_apply hc').deriv
  rw [h1.deriv_eq, h3, hessian, map_neg, sub_eq_add_neg]
  rfl

/-- The Hessian is additive in the function. -/
theorem hessian_add (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (u v : E) :
    hessian g (fun z => f z + h z) y u v = hessian g f y u v + hessian g h y u v := by
  have h1 : fderiv ℝ (fun z => f z + h z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ h z := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hz hz'
    exact fderiv_fun_add (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))
  rw [hessian, h1.fderiv_eq, h1.self_of_nhds, fderiv_fun_add
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)), hessian, hessian]
  simp
  ring

/-- The product rule `∇²(fh) = f ∇²h + h ∇²f + df ⊗ dh + dh ⊗ df`. -/
theorem hessian_mul (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (u v : E) :
    hessian g (fun z => f z * h z) y u v = f y * hessian g h y u v + h y * hessian g f y u v +
      fderiv ℝ f y u * fderiv ℝ h y v + fderiv ℝ h y u * fderiv ℝ f y v := by
  have h1 : fderiv ℝ (fun z => f z * h z) =ᶠ[𝓝 y]
      fun z => f z • fderiv ℝ h z + h z • fderiv ℝ f z := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hz hz'
    exact fderiv_fun_mul (hz.differentiableAt (by simp)) (hz'.differentiableAt (by simp))
  have hf1 := (hf.differentiableAt (by simp)).hasFDerivAt
  have hh1 := (hh.differentiableAt (by simp)).hasFDerivAt
  have hf2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hh2 := ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h2 : fderiv ℝ (fun z => f z • fderiv ℝ h z + h z • fderiv ℝ f z) y = _ :=
    ((hf1.smul hh2).add (hh1.smul hf2)).fderiv
  rw [hessian, h1.fderiv_eq, h1.self_of_nhds, h2, hessian, hessian]
  simp
  ring

end General

/-- The Hessian does not depend on the coordinates: if `τ` pulls the metric `m'` back to `m`, then
`∇²(f ∘ τ) (u, v) = ∇²f (dτ u, dτ v)`. -/
theorem hessian_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {m m' : E → E →L[ℝ] E →L[ℝ] ℝ} {U U' : Set E} {τ : E → E} {y : E}
    {f : E → ℝ} (hm : IsMetricOn m U) (hm' : IsMetricOn m' U') (hy : y ∈ U) (hy' : τ y ∈ U')
    (hτ : ContDiffAt ℝ 2 τ y) (hp : PullsBackNear m m' τ y) (hf : ContDiffAt ℝ 2 f (τ y))
    (u v : E) :
    hessian m (fun z => f (τ z)) y u v = hessian m' f (τ y) (fderiv ℝ τ y u) (fderiv ℝ τ y v) := by
  have h1 : fderiv ℝ (fun z => f (τ z)) =ᶠ[𝓝 y] fun z => (fderiv ℝ f (τ z)).comp (fderiv ℝ τ z) := by
    filter_upwards [hτ.eventually (by simp), hτ.continuousAt.eventually (hf.eventually (by simp))]
      with z hz hz'
    exact fderiv_fun_comp z (hz'.differentiableAt (by simp)) (hz.differentiableAt (by simp))
  have hτ1 := (hτ.differentiableAt (by simp)).hasFDerivAt
  have hτ2 := ((hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hf2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h2 : fderiv ℝ (fun z => (fderiv ℝ f (τ z)).comp (fderiv ℝ τ z)) y = _ :=
    ((hf2.comp y hτ1).clm_comp hτ2).fderiv
  rw [hessian, h1.fderiv_eq, h1.self_of_nhds, h2, hessian]
  simp [_root_.Riemannian.fderiv_christoffel hm hm' hy hy' hτ hp]

section Warped

open _root_.Riemannian (E3 coord)

/-- The Hessian of a function `F` of `r` alone, for the metric `dr² + f(r)² dμ² + h(r)² dλ²`:
`F'' dr² + F' (f f' dμ² + h h' dλ²)`. -/
theorem hessian_warped {f h F : ℝ → ℝ} {y : E3} (hf : DifferentiableAt ℝ f (y 0))
    (hh : DifferentiableAt ℝ h (y 0)) (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0)
    (hF : ContDiffAt ℝ 2 F (y 0)) (u v : E3) :
    hessian (warpedMetric f h) (fun z => F (z 0)) y u v =
      deriv (deriv F) (y 0) * (u 0 * v 0) + deriv F (y 0) *
        (f (y 0) * deriv f (y 0) * (u 1 * v 1) + h (y 0) * deriv h (y 0) * (u 2 * v 2)) := by
  have hc : ∀ z : E3, HasFDerivAt (fun z : E3 => z 0) (coord 0) z := fun z => (coord 0).hasFDerivAt
  have h1 : fderiv ℝ (fun z : E3 => F (z 0)) =ᶠ[𝓝 y] fun z => deriv F (z 0) • coord 0 := by
    filter_upwards [(hc y).continuousAt.eventually (hF.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt z (hc z)).fderiv
  have h2 : HasDerivAt (deriv F) (deriv (deriv F) (y 0)) (y 0) :=
    (_root_.Riemannian.differentiableAt_deriv_of_contDiffAt hF).hasDerivAt
  have h3 : HasFDerivAt (fun z : E3 => deriv F (z 0)) (deriv (deriv F) (y 0) • coord 0) y :=
    HasDerivAt.comp_hasFDerivAt (h₂ := deriv F) y h2 (hc y)
  rw [hessian, h1.fderiv_eq, h1.self_of_nhds, (h3.smul_const (coord 0)).fderiv,
    _root_.Riemannian.Warped.christoffel_eq hf hh hf0 hh0, _root_.Riemannian.warpedChristoffel]
  simp
  ring

/-- Half the square of the distance from the axis, in cylindrical coordinates `dr² + r² dμ² + dλ²`
of flat space, has the Hessian `dr² + r² dμ²`. -/
theorem hessian_cylindrical {y : E3} (hy : y 0 ≠ 0) (u v : E3) :
    hessian (warpedMetric (fun r => r) fun _ => 1) (fun z => z 0 ^ 2 / 2) y u v =
      u 0 * v 0 + y 0 ^ 2 * (u 1 * v 1) := by
  have hF : deriv (fun r : ℝ => r ^ 2 / 2) = fun r => r := by
    funext r
    simp
  rw [hessian_warped (f := fun r => r) (h := fun _ => 1) (F := fun r => r ^ 2 / 2)
    differentiableAt_id (differentiableAt_const _) hy one_ne_zero (by fun_prop), hF]
  simp
  ring

/-- In hyperbolic space `dr² + e^{2r} (dμ² + dλ²)` the function `eʳ` has the Hessian `eʳ g`. -/
theorem hessian_hyperbolic (y u v : E3) :
    hessian (warpedMetric Real.exp Real.exp) (fun z => Real.exp (z 0)) y u v =
      Real.exp (y 0) * warpedMetric Real.exp Real.exp y u v := by
  rw [hessian_warped Real.differentiableAt_exp Real.differentiableAt_exp (Real.exp_ne_zero _)
    (Real.exp_ne_zero _) Real.contDiff_exp.contDiffAt, warpedMetric_apply]
  simp
  ring

end Warped

end Published3.Riemannian
