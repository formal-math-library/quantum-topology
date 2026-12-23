/-
Tests for the biquadratic form of the curvature.
-/
import Canon.Lemmas.Links3.Riemannian.BiquadraticCurvature
import Canon.Published3.Riemannian.BiquadraticCurvature
import Canon.Riemannian.Witnesses

/-!
# Tests for the biquadratic form of the curvature

* It is the sectional curvature times the square of the area of the parallelogram; it is symmetric
  and vanishes on proportional vectors.
* It is given by the second derivatives of the metric and its Christoffel symbols.
* For `dr² + f(r)² dμ² + h(r)² dλ²` all values are computed; on the round sphere `S³` it is the
  square of the area, in hyperbolic space minus that square, in flat space zero.
-/

namespace Published3.Riemannian

open _root_.Riemannian (IsMetricOn christoffel sectionalCurvature warpedMetric warpedMetric_apply E3)

set_option maxSynthPendingDepth 3

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- The form is the sectional curvature times the square of the area of the parallelogram. -/
theorem biquadraticCurvature_eq_sectionalCurvature_mul (hg : IsMetricOn g U) (hy : y ∈ U) {u v : E}
    (huv : LinearIndependent ℝ ![u, v]) :
    biquadraticCurvature g y u v =
      sectionalCurvature g y u v * (g y u u * g y v v - g y u v ^ 2) := by
  rw [sectionalCurvature, div_mul_cancel₀ _
    (_root_.Riemannian.gram_pos _ (hg.symm y) (hg.pos y hy) huv).ne', biquadraticCurvature,
    hg.apply_curvature_swap hy]

/-- The form in coordinates, by the second derivatives of the metric and its Christoffel symbols:
`∂_u ∂_v g (u, v) − ½ ∂_u² g (v, v) − ½ ∂_v² g (u, u) + g (Γ (u, v), Γ (u, v)) −
g (Γ (u, u), Γ (v, v))`. -/
theorem biquadraticCurvature_coordinates (hg : IsMetricOn g U) (hy : y ∈ U) (u v : E) :
    biquadraticCurvature g y u v = fderiv ℝ (fderiv ℝ g) y u v u v
      - 1 / 2 * fderiv ℝ (fderiv ℝ g) y u u v v - 1 / 2 * fderiv ℝ (fderiv ℝ g) y v v u u
      + g y (christoffel g y u v) (christoffel g y u v)
      - g y (christoffel g y u u) (christoffel g y v v) :=
  biquadraticCurvature_eq hg hy u v

/-- The form is symmetric. -/
theorem biquadraticCurvature_symm (hg : IsMetricOn g U) (hy : y ∈ U) (u v : E) :
    biquadraticCurvature g y u v = biquadraticCurvature g y v u := by
  rw [biquadraticCurvature, hg.apply_curvature_swap hy, biquadraticCurvature,
    _root_.Riemannian.curvature, _root_.Riemannian.curvature]
  simp only [map_add, map_sub, add_apply, sub_apply]
  ring

/-- The form vanishes on proportional vectors. -/
theorem biquadraticCurvature_smul (hg : IsMetricOn g U) (hy : y ∈ U) (u : E) (c : ℝ) :
    biquadraticCurvature g y (c • u) u = 0 := by
  have h := hg.apply_curvature_swap hy (c • u) u u u
  rw [biquadraticCurvature, map_smul, smul_eq_mul, self_eq_neg.1 h, mul_zero]

end General

/-- The values for the metric `dr² + f(r)² dμ² + h(r)² dλ²`. -/
theorem biquadraticCurvature_warped {f h : ℝ → ℝ} {y : E3} (hf : ContDiffAt ℝ 2 f (y 0))
    (hh : ContDiffAt ℝ 2 h (y 0)) (hf0 : f (y 0) ≠ 0) (hh0 : h (y 0) ≠ 0) (u v : E3) :
    biquadraticCurvature (warpedMetric f h) y u v =
      -(deriv (deriv f) (y 0) * f (y 0) * (u 0 * v 1 - u 1 * v 0) ^ 2
        + deriv (deriv h) (y 0) * h (y 0) * (u 0 * v 2 - u 2 * v 0) ^ 2
        + deriv f (y 0) * deriv h (y 0) * f (y 0) * h (y 0) * (u 1 * v 2 - u 2 * v 1) ^ 2) := by
  rw [biquadraticCurvature, _root_.Riemannian.Warped.curvature_apply hf hh hf0 hh0]
  ring

/-- On the round sphere `S³`, with the metric `dr² + sin² r dμ² + cos² r dλ²`, the form is the
square of the area of the parallelogram. -/
theorem biquadraticCurvature_sphere {y : E3} (hs : Real.sin (y 0) ≠ 0) (hc : Real.cos (y 0) ≠ 0)
    (u v : E3) :
    biquadraticCurvature (warpedMetric Real.sin Real.cos) y u v =
      warpedMetric Real.sin Real.cos y u u * warpedMetric Real.sin Real.cos y v v
        - warpedMetric Real.sin Real.cos y u v ^ 2 := by
  rw [biquadraticCurvature_warped Real.contDiff_sin.contDiffAt Real.contDiff_cos.contDiffAt hs hc]
  simp [warpedMetric_apply]
  ring

/-- In hyperbolic space, with the metric `dr² + e^{2r} (dμ² + dλ²)`, the form is minus the square
of the area of the parallelogram. -/
theorem biquadraticCurvature_hyperbolic (y u v : E3) :
    biquadraticCurvature (warpedMetric Real.exp Real.exp) y u v =
      -(warpedMetric Real.exp Real.exp y u u * warpedMetric Real.exp Real.exp y v v
        - warpedMetric Real.exp Real.exp y u v ^ 2) := by
  rw [biquadraticCurvature_warped Real.contDiff_exp.contDiffAt Real.contDiff_exp.contDiffAt
    (Real.exp_ne_zero _) (Real.exp_ne_zero _)]
  simp [warpedMetric_apply]
  ring

end Published3.Riemannian
