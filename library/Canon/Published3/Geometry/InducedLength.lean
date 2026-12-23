/-
The length distance that a map into a metric space induces on its domain.
-/
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Topology.Path

/-!
# The induced length distance

A continuous map `f : E → Y` to a metric space gives lengths to the paths of `E`: the length of a
path is the length of its image in `Y`.  Shortest paths then define a distance on `E`.  For the
inclusion of a subset of `Y` this is the intrinsic distance of the subset, and for a covering of a
Riemannian manifold it is the distance of the lifted metric.

## Main definitions

* `Published3.inducedLengthEDist f`: the length distance that `f` induces on its domain.
-/

open scoped ENNReal

namespace Published3

/-- The **length distance induced by a map** `f : E → Y` from a topological space to a metric space:
the distance of two points `p` and `q` of `E` is the infimum of the lengths of `f ∘ c` over the
paths `c` from `p` to `q` in `E`.

See more: standard textbooks
Convention: the length of a curve is its total variation; the distance is `∞` if no path from `p` to `q` has finite length. -/
noncomputable def inducedLengthEDist {E Y : Type*} [TopologicalSpace E] [PseudoEMetricSpace Y]
    (f : E → Y) (p q : E) : ℝ≥0∞ :=
  ⨅ c : Path p q, eVariationOn (f ∘ c) Set.univ

end Published3
