import Canon.Geometry.Metric.SlimTriangles

/-!
# Geodesic spaces

## Main definitions

* `Published.Geometry.IsGeodesicSpace X`: any two points of `X` are joined by a geodesic.
-/

namespace Published.Geometry

/-- The space `X` is a **geodesic space**: any two of its points are joined by a geodesic, a curve
that preserves distances on an interval `[0, L]` and goes from the one point to the other.

See more: masur-minsky-geometry-complex-curves p.6
Convention: stated for distances that may be infinite, or zero between distinct points, which in a geodesic space does not happen; a nonempty geodesic space is path-connected, and the empty space counts as geodesic. -/
def IsGeodesicSpace (X : Type*) [PseudoEMetricSpace X] : Prop :=
  ∀ x y : X, ∃ (γ : ℝ → X) (L : ℝ), EMetric.IsGeodesic γ L x y

end Published.Geometry
