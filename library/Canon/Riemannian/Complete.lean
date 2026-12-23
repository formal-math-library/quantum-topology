/-
Complete Riemannian metrics.
-/
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Complete Riemannian metrics

A Riemannian metric `g` on a manifold `M` gives each `C¹` path `γ` the length `∫ √(g(γ', γ'))`,
and the Riemannian distance of two points is the infimum of the lengths of the paths joining
them. The metric is complete when `M` with this distance is a complete metric space.

* `Riemannian.IsComplete g`: every sequence of `M` that is a Cauchy sequence for the Riemannian
  distance of `g` converges for this distance.

The metric is a smooth Riemannian metric of Mathlib on the tangent bundle of `M`, a
`Bundle.ContMDiffRiemannianMetric`.
-/

open scoped Manifold ContDiff
open Bundle

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A smooth Riemannian metric `g` on a smooth manifold `M` is complete when `M` is a complete
metric space for the Riemannian distance `d` of `g`: every Cauchy sequence converges. A sequence
`u` is a Cauchy sequence when for each `ε > 0` there is `N` with `d (u m) (u k) < ε` for all
`m`, `k` beyond `N`, and it converges to `x` when for each `ε > 0` there is `N` with
`d (u m) x < ε` for all `m` beyond `N`. The distance `d` is `Manifold.riemannianEDist` of Mathlib
for the inner products `g` on the tangent spaces: the infimum of the lengths of the `C¹` paths
between the two points.

See more: purcell-hyperbolic-knot-theory p.56
Convention: a Riemannian metric is complete when its Riemannian distance, the infimum of lengths of C¹ paths, is a complete distance (by the Hopf–Rinow theorem this is geodesic completeness); the distance is infinite between points that no path joins, as in different components. -/
def IsComplete
    (g : ContMDiffRiemannianMetric 𝓘(ℝ, E) ∞ E (fun x : M => TangentSpace 𝓘(ℝ, E) x)) : Prop :=
  letI : RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x) := ⟨g.toRiemannianMetric⟩
  ∀ u : ℕ → M,
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ k ≥ N,
      Manifold.riemannianEDist 𝓘(ℝ, E) (u m) (u k) < ENNReal.ofReal ε) →
    ∃ x, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N,
      Manifold.riemannianEDist 𝓘(ℝ, E) (u m) x < ENNReal.ofReal ε

end Riemannian
