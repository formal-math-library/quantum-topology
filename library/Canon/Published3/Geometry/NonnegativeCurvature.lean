/-
Metric spaces of non-negative curvature in the sense of Alexandrov.
-/
import Canon.Published.Geometry.GeodesicSpace
import Canon.Published2.Metric.Geodesic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Spaces of non-negative curvature

A geodesic metric space has non-negative curvature when its geodesic triangles are at least as thick
as Euclidean triangles with the same side lengths.  Complete Riemannian manifolds of non-negative
sectional curvature and their limits are examples.

## Main definitions

* `Published3.IsNonnegativelyCurved X`: the metric space `X` has non-negative curvature.
-/

namespace Published3

open Published.Geometry Published2.Metric

/-- The metric space `X` has **non-negative curvature** in the sense of Alexandrov.  It is geodesic,
and for a geodesic `γ` from `x` to `y` and a point `p` the distance from `p` to `γ t` is at least
that in the plane, from the corner `p'` of a triangle with the same side lengths to the
corresponding point of the side from `x'` to `y'`.

See more: standard textbooks
Convention: the comparison is asked of all geodesic triangles; for a complete space it is enough to ask it of small ones, by the theorem of Toponogov.  Completeness is not part of the notion. -/
def IsNonnegativelyCurved (X : Type*) [PseudoMetricSpace X] : Prop :=
  IsGeodesicSpace X ∧
    ∀ (p x y : X) (γ : Path x y), IsGeodesicPath γ →
      ∀ p' x' y' : EuclideanSpace ℝ (Fin 2),
        dist p' x' = dist p x → dist p' y' = dist p y → dist x' y' = dist x y →
          ∀ t : unitInterval, dist p' (AffineMap.lineMap x' y' (t : ℝ)) ≤ dist p (γ t)

end Published3
