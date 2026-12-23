/-
Tests for the heat operator on covariant tensor fields.
-/
import Canon.Lemmas.Links3.Riemannian.RoughLaplacian
import Canon.Published3.Riemannian.HeatOperator
import Canon.Published3.Riemannian.RoughLaplacian.Sanity

/-!
# Tests for the heat operator

* On functions it is `∂_t f - Δ f`, with the Laplacian `Published3.Riemannian.laplacian`.
* On Euclidean space `|x|² + 2 n t` solves the heat equation.
* A metric `g t` is parallel, so `(∂_t - Δ) g = ∂_t g`, which is `-2 Ric` for a Ricci flow.
* The Laplacian is that of the metric of the same time: for the metric `e^t |dx|²` on `ℝⁿ` the
  function `|x|²` has `(∂_t - Δ) |x|² = -2 n e^{-t}`.
-/

namespace Published3.Riemannian.HeatOperatorSanity

open _root_.Riemannian

variable {n m : ℕ}
  {g : ℝ → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {t : ℝ} {y : EuclideanSpace ℝ (Fin n)}

/-- On functions the heat operator is `∂_t f - Δ f`. -/
theorem heatOperator_function {f : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffAt ℝ 2 (f t) y)
    (I : Fin 0 → Fin n) :
    heatOperator g (fun s _ => f s) t I y =
      deriv (fun s => f s y) t - laplacian (g t) (f t) y := by
  rw [heatOperator, RoughLaplacianSanity.roughLaplacian_function hf]

/-- On Euclidean space the function `|x|² + 2 n t` solves the heat equation. -/
theorem heatOperator_euclidean (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (I : Fin 0 → Fin n) :
    heatOperator (fun _ _ => innerSL ℝ) (fun s _ x => ‖x‖ ^ 2 + 2 * n * s) t I y = 0 := by
  have h1 : deriv (fun s : ℝ => ‖y‖ ^ 2 + 2 * (n : ℝ) * s) t = 2 * (n : ℝ) :=
    (((hasDerivAt_id t).const_mul (2 * n : ℝ)).const_add (‖y‖ ^ 2)).deriv.trans (mul_one _)
  rw [heatOperator, FlatMetric.roughLaplacian_normSq, h1, inverseMetric_innerSL, Matrix.trace_one,
    Fintype.card_fin, sub_self]

/-- The metric is parallel, so the heat operator gives the derivative of the metric in the time. -/
theorem heatOperator_metric {U : Set (EuclideanSpace ℝ (Fin n))} (hg : IsMetricOn (g t) U)
    (hy : y ∈ U) (I : Fin 2 → Fin n) :
    heatOperator g
      (fun s J z => g s z (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (J 1) 1)) t I y =
      deriv (fun s => g s y (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) t := by
  rw [heatOperator, RoughLaplacianSanity.roughLaplacian_metric hg hy, sub_zero]

/-- For the metric `e^t |dx|²` on `ℝⁿ` the function `|x|²` has `(∂_t - Δ) |x|² = -2 n e^{-t}`. -/
theorem heatOperator_exp (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) (I : Fin 0 → Fin n) :
    heatOperator (fun s _ => Real.exp s • innerSL ℝ) (fun _ _ x => ‖x‖ ^ 2) t I y =
      -(2 * n * Real.exp (-t)) := by
  have h := FlatMetric.roughLaplacian_normSq (Real.exp t • innerSL ℝ)
    (inverseMetric fun _ => Real.exp t • innerSL ℝ) 0 I y
  simp only [add_zero] at h
  rw [heatOperator, h, FlatMetric.inverseMetric_smul (Real.exp_ne_zero t), Real.exp_neg]
  simp
  ring

end Published3.Riemannian.HeatOperatorSanity
