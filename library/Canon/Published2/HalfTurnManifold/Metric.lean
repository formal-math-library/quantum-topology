/-
The flat metric of the half-turn manifold.
-/
import Canon.Lemmas.Links2.HalfTurnManifold.Projection

/-!
# The flat metric of the half-turn manifold

The half-turn manifold is the quotient of `ℝ³` by a group of isometries, so the Euclidean metric
descends to it.

## Main definitions

* `Published2.HalfTurnManifold.metric`: its flat Riemannian metric.
-/

open Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Published2.HalfTurnManifold

/-- The **flat metric** of the half-turn manifold: the only Riemannian metric for which the
projection from `ℝ³` with its Euclidean metric is a local isometry.

See more: standard textbooks -/
def metric : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun q : Space => TangentSpace (𝓡 3) q) :=
  existsUnique_metric.choose

end Published2.HalfTurnManifold
