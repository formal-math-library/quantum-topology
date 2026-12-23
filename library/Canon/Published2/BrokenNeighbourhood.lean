/-
Neighbourhoods of broken trajectories.
-/
import Canon.Published2.Pregluing
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Neighbourhoods of broken trajectories

A space of trajectories is made compact by adding the broken trajectories, the pairs of trajectories
the second of which begins where the first one ends.  A trajectory is near such a pair when it
follows the first member, spends a long time near the common end, and then follows the second one:
it is uniformly close to a splice of the two at two times that are far apart.

## Main definition

* `Published2.BrokenNeighbourhood.neighbourhood ε u v`: the `ε`-neighbourhood of the broken
  trajectory `(u, v)`.
-/

open Published2.Pregluing

namespace Published2.BrokenNeighbourhood

/-- The *`ε`-neighbourhood* of the broken trajectory `(u, v)`.  Here `u` and `v` are maps of the
strip or cylinder `A × ℝ` to a metric space, the last coordinate being time, and `v` begins where
`u` ends.  The neighbourhood consists of the maps `w` for which there are two times `a` and `b` with
`b - a > 1 / ε` such that the uniform distance of `w` and the splice of `u`, moved to the time `a`,
and `v`, moved to the time `b`, is less than `ε`.  For all `ε > 0`, these are the unbroken maps in
the basic neighbourhoods of `(u, v)` in the compactification by broken trajectories.

See more: standard textbooks
Convention: one number `ε` bounds the distance and, by its inverse, the time between the two members. -/
def neighbourhood {A X : Type*} [PseudoMetricSpace X] (ε : ℝ) (u v : A × ℝ → X) : Set (A × ℝ → X) :=
  {w | ∃ a b, 1 / ε < b - a ∧ ∃ δ < ε, ∀ p, dist (w p) (splice a b u v p) ≤ δ}

end Published2.BrokenNeighbourhood
