/-
Balls of the distance of a Riemannian metric.
-/
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Geodesic balls of a Riemannian metric

A manifold can carry several Riemannian metrics, for instance along a flow, so the balls are
indexed by the metric and not by an instance on the tangent bundle.

* `Riemannian.ball g x r`: the points at `g`-distance less than `r` from `x`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- The open ball of radius `r` about `x` for the Riemannian metric `g`: the set of points `y`
that are joined to `x` at distance less than `r`, where the distance is
`Manifold.riemannianEDist` of Mathlib for the inner products `g`, the infimum of the `g`-lengths
of the `C¹` paths from `x` to `y`.

See more: standard textbooks
Convention: balls are open and measured with the Riemannian distance of g, which is infinite between different components; for r ≤ 0 the ball is empty. -/
def ball (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x))
    (x : M) (r : ℝ) : Set M :=
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  {y | Manifold.riemannianEDist 𝓘(ℝ, E) x y < ENNReal.ofReal r}

end Riemannian
