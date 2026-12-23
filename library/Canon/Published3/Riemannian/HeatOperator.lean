/-
The heat operator on covariant tensor fields that depend on time.
-/
import Canon.Published3.Riemannian.InverseMetric
import Canon.Published3.Riemannian.RoughLaplacian
import Canon.Riemannian.Christoffel
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The heat operator on tensor fields

Under the Ricci flow the curvature and its covariant derivatives satisfy heat equations with terms
of lower order, `(∂_t - Δ) S = …`.

* `Published3.Riemannian.heatOperator g S t`: the tensor field `(∂_t - Δ) S` at the time `t`, for
  metrics `g t` and tensor fields `S t` that depend on the time, in local coordinates.
-/

namespace Published3.Riemannian

/-- The **heat operator** `∂_t - Δ` on covariant `m`-tensor fields `S t` that depend on the time, in
components: `∂_t S_{i₁…iₘ} - ∑ g^{ab} ∇_a ∇_b S_{i₁…iₘ}` at the time `t`, with the rough Laplacian
of the metric `g t` of the same time.

See more: standard notion (heat operator on tensor fields, for a metric that depends on time)
Convention: the metrics are given in coordinates, as functions from ℝⁿ to bilinear forms; the derivative in the time is that of each component, and 0 where the component is not differentiable in the time; where the metric is degenerate its inverse matrix is 0. -/
noncomputable def heatOperator {n m : ℕ}
    (g : ℝ → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : ℝ → CovariantTensor n m) (t : ℝ) : CovariantTensor n m := fun I y =>
  deriv (fun s => S s I y) t -
    roughLaplacian (_root_.Riemannian.christoffel (g t)) (inverseMetric (g t)) (S t) I y

end Published3.Riemannian
