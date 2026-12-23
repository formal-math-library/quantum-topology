/-
The Gromov product of two points of a metric space at a base point.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The Gromov product

For two points `x` and `y` of a metric space, seen from a base point `p`, the Gromov product
`(x | y)_p` measures for how long the ways from `p` to `x` and to `y` can run together. In a tree it
is the distance from `p` to the geodesic from `x` to `y`.

## Main definitions

* `Published3.gromovProduct p x y`: the Gromov product `(x | y)_p`.
-/

namespace Published3

/-- The **Gromov product** `(x | y)_p = (d(p, x) + d(p, y) - d(x, y)) / 2` of the points `x` and `y`
of a metric space with respect to the base point `p`.

See more: standard textbooks -/
noncomputable def gromovProduct {X : Type*} [PseudoMetricSpace X] (p x y : X) : ℝ :=
  (dist p x + dist p y - dist x y) / 2

end Published3
