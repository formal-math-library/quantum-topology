/-
Bounds for the sectional curvatures of a Riemannian manifold.
-/
import Canon.Riemannian.Pinched

/-!
# Bounds for the sectional curvatures of a Riemannian manifold

* `Published3.Riemannian.SectionalCurvatureIn g s K`: the sectional curvatures of the metric `g`
  at the points of the set `s` lie in the set `K` of real numbers.
-/

open scoped Manifold ContDiff
open Bundle

namespace Published3.Riemannian

open _root_.Riemannian (sectionalCurvature)
open _root_.Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The **sectional curvatures** of the Riemannian metric `g` at the points of the subset `s` of the
manifold `M` lie in the set `K`. For `K = [κ, ∞)` they are bounded below by `κ` on `s`; for `s = M`
and `K = [0, ∞)` the metric has non-negative sectional curvature.

See more: standard textbooks
Convention: at each point the curvatures are computed in the preferred chart, on linearly independent pairs of vectors; every chart gives the same. -/
def SectionalCurvatureIn
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x)) (s : Set M) (K : Set ℝ) : Prop :=
  ∀ x ∈ s, ∀ u v : EuclideanSpace ℝ (Fin n), LinearIndependent ℝ ![u, v] →
    sectionalCurvature (chartMetric g.inner (chartAt (EuclideanSpace ℝ (Fin n)) x))
      (chartAt (EuclideanSpace ℝ (Fin n)) x x) u v ∈ K

end Published3.Riemannian
