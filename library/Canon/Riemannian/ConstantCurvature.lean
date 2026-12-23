/-
Riemannian metrics of constant sectional curvature.
-/
import Canon.Riemannian.Pinched

/-!
# Metrics of constant sectional curvature

* `Riemannian.HasConstantCurvature g κ`: all sectional curvatures of the metric `g` are `κ`.
  For `κ = -1` these are the hyperbolic metrics.
-/

open scoped Manifold ContDiff
open Bundle

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The Riemannian metric `g` on the `n`-manifold `M` has constant sectional curvature `κ`: in
each chart of the atlas, at each point of the chart and for each linearly independent pair `u`,
`v`, the sectional curvature of the coordinate expression of `g` on the plane of `u` and `v` is
`κ`. With `κ = -1` the metric is hyperbolic.

See more: purcell-hyperbolic-knot-theory p.279
See more: afw-3-manifold-groups p.11
Convention: curvature is read in the charts of the atlas on linearly independent pairs; in dimensions below 2 there are no planes and the condition is empty. -/
def HasConstantCurvature
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (κ : ℝ) : Prop :=
  ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ y ∈ e.target, ∀ u v : EuclideanSpace ℝ (Fin n),
    LinearIndependent ℝ ![u, v] →
      sectionalCurvature (AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e) y u v = κ

end Riemannian
