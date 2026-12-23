/-
The quasilinearization of a metric space.
-/
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# The quasilinearization of a metric space

An ordered pair `(a, b)` of points of a metric space is thought of as the vector from `a` to `b`.
Two such vectors have a scalar product, which is computed from the distances of their end points by
the formula that holds in a Euclidean space.

## Main definitions

* `Published.Geometry.quasiInner a b c d`: the scalar product of the vector from `a` to `b` and the
  vector from `c` to `d`.
-/

namespace Published.Geometry

/-- The *quasilinearization* of a metric space, after Berg and Nikolaev: the scalar product
`⟨ab, cd⟩ = (d(a, d)² + d(b, c)² - d(a, c)² - d(b, d)²) / 2` of the vector from `a` to `b` and the
vector from `c` to `d`.

For two vectors that start at the same point `o` it is
`⟨ox, oy⟩ = (d(o, x)² + d(o, y)² - d(x, y)²) / 2`, the value given by the law of cosines.

See more: standard textbooks -/
noncomputable def quasiInner {X : Type*} [PseudoMetricSpace X] (a b c d : X) : ℝ :=
  (dist a d ^ 2 + dist b c ^ 2 - dist a c ^ 2 - dist b d ^ 2) / 2

end Published.Geometry
