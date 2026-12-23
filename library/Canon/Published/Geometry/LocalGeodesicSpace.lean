/-
The exponential map of a metric space.
-/
import Canon.Published2.Metric.Geodesic

/-!
# The exponential map of a metric space

For a point `p` of a metric space `X`, the local geodesics `c : [0, 1] → X` of constant speed that
start at `p` form a space, with the supremum metric. The exponential map sends `c` to its end
`c 1`. For a complete space whose metric is locally convex it is the universal covering map, which
is how the Cartan–Hadamard theorem is proved for metric spaces.

## Main definitions

* `Published.Geometry.exponentialMap p`: the map that sends a local geodesic from `p` to its end.
-/

namespace Published.Geometry

/-- The exponential map of a metric space at the point `p`: it sends a local geodesic
`c : [0, 1] → X` of any constant speed that starts at `p` to its end `c 1`.

Original citation: Bridson, Haefliger, Metric Spaces of Non-Positive Curvature.
See more: Poulsen, A gentle introduction to CAT(0) spaces, arXiv:2406.09883, Definition 3.5.7;
Alexander, Kapovitch, Petrunin, Alexandrov geometry, arXiv:1903.08539 -/
def exponentialMap {X : Type*} [PseudoMetricSpace X] (p : X)
    (c : Published2.Metric.localGeodesicsFrom p) : X :=
  c.1 1

end Published.Geometry
