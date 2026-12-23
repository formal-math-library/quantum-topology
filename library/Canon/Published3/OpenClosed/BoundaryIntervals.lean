/-
Intervals embedded in the boundary of an open-closed surface, and the free boundary that they leave.
-/
import Mathlib.Topology.UnitInterval

/-!
# Open boundary intervals and the free boundary

The boundary of an open-closed surface is a closed curve `B`, which need not be connected.  Apart
from the circles at which other surfaces may be glued, it carries finitely many disjoint intervals,
at which surfaces may be glued as well.  The rest of the boundary is free.

## Main definitions

* `Published3.BoundaryIntervals B I`: intervals in `B` indexed by `I`.
* `Published3.BoundaryIntervals.free`: the free part of `B`.
-/

open Set

namespace Published3

/-- The **open boundary intervals** of a surface whose boundary is the curve `B`: finitely many
intervals, indexed by `I`, which are embedded in `B`, are pairwise disjoint, end points included,
and are parametrised by `[0, 1]`.

See more: costello-tcft-calabi-yau p.5
See more: lauda-pfeiffer-open-closed-strings p.14
Convention: `B` may be any topological space; for a surface it is the union of those boundary circles which are not closed-string boundaries. -/
structure BoundaryIntervals (B : Type*) [TopologicalSpace B] (I : Type*) where
  /-- There are finitely many intervals. -/
  finite : Finite I
  /-- The parametrisation of an interval. -/
  interval : I → unitInterval → B
  /-- The intervals are embedded. -/
  isEmbedding : ∀ i, Topology.IsEmbedding (interval i)
  /-- Different intervals have no common point. -/
  eq_of_interval_eq : ∀ i j s t, interval i s = interval j t → i = j

/-- The **free boundary**: what the open boundary intervals leave of the boundary, together with
their end points, that is, the complement of the interiors of the intervals.

See more: costello-tcft-calabi-yau p.5
See more: lauda-pfeiffer-open-closed-strings p.14
Convention: the end points of the intervals, the corners of the surface, belong to the free boundary, as they do to the coloured boundary of Lauda and Pfeiffer. -/
def BoundaryIntervals.free {B : Type*} [TopologicalSpace B] {I : Type*}
    (S : BoundaryIntervals B I) : Set B :=
  (⋃ i, S.interval i '' Ioo 0 1)ᶜ

end Published3
