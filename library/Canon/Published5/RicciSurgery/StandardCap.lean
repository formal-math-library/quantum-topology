/-
Standard caps: the metrics that are glued in by surgery on a Riemannian three-manifold.
-/
import Canon.Published5.RicciSurgery.Neck

/-!
# Standard caps

* `Published5.RicciSurgery.IsStandardCap k`: the metric `k` on `ℝ³` is a standard cap, a half-cylinder
  closed by a ball.
-/

open scoped Manifold ContDiff

namespace Published5.RicciSurgery

/-- The Riemannian metric `k` on `ℝ³` is a standard cap: it is rotationally symmetric, has sectional
curvature at least zero, and outside the unit ball it is the product of a half-line and the round
two-sphere of scalar curvature one.

See more: Perelman (2003), Ricci flow with surgery on three-manifolds, 2
Convention: the coordinates are chosen such that the metric is that of the cylinder outside the unit ball, where the source takes some ball. -/
structure IsStandardCap (k : RiemannianMetric 3 (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The metric is rotationally symmetric. -/
  inner_map (A : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (y u v : EuclideanSpace ℝ (Fin 3)) : k.inner (A y) (A u) (A v) = k.inner y u v
  /-- Its sectional curvatures are not negative. -/
  sectionalCurvature_nonneg (y u v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ Riemannian.sectionalCurvature k.inner y u v
  /-- Outside the unit ball it is the cylinder. -/
  eq_cylinder (y : EuclideanSpace ℝ (Fin 3)) : 1 ≤ ‖y‖ → k.inner y = cylinder y

end Published5.RicciSurgery
