/-
The sectional curvatures of a Riemannian metric at a point.
-/
import Canon.Published5.RicciSurgery.ScalarCurvature

/-!
# The sectional curvatures at a point

* `Published5.RicciSurgery.sectionalCurvatures g x`: the set of the sectional curvatures of the
  metric `g` at the point `x`.
-/

open scoped Manifold ContDiff

namespace Published5.RicciSurgery

/-- The set of the sectional curvatures of the Riemannian metric `g` at the point `x`, one for each
plane in the tangent space. A plane is given by two linearly independent vectors.

See more: standard textbooks
Convention: the unit sphere has sectional curvature 1; in dimensions 0 and 1 there are no planes. -/
def sectionalCurvatures {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    (g : RiemannianMetric n M) (x : M) : Set ℝ :=
  let e := chartAt (EuclideanSpace ℝ (Fin n)) x
  let G := Riemannian.AdmitsCompleteMetricWithCurvatureIn.chartMetric g.inner e
  {κ | ∃ v w, LinearIndependent ℝ ![v, w] ∧ Riemannian.sectionalCurvature G (e x) v w = κ}

end Published5.RicciSurgery
