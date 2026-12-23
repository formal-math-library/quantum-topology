import Canon.MarkedSurface.Skein
import Mathlib.Data.Set.Card

/-!
# Loops and monogons that reduce a diagram on a marked surface

A diagram on a marked surface is recorded by the set of its points, as in
`MarkedSurface.IsCurveDiagram`.  It is reduced at a disc of the surface: a loop of the diagram
bounds a disc that misses the rest of the diagram and contains no marked point, or exactly one; or
an arc from a marked point to itself bounds a disc in which nothing else lies.

## Main definitions

* `Published2.MarkedSurface.IsLoopRemoval M K K' k`: the diagram `K'` is `K` without a loop that
  bounds a disc with `k` marked points.
* `Published2.MarkedSurface.HasMonogon M K`: the diagram `K` has an embedded monogon at a marked
  point.
-/

namespace Published2.MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The diagram `K'` is the diagram `K` with a **loop removed** that bounds a disc with exactly
`k` marked points.  That is, `K` is the union of `K'` and the boundary circle of a closed disc
embedded in the surface; the disc does not meet `K'`, and exactly `k` points of the set `M` of
marked points lie in it, none of them on the circle.  For `k = 0` the loop is an unknot, for
`k = 1` it surrounds a puncture; these are the loops removed by the reductions (U) and (P).

See more: thurston-positive-basis-skein p.4
See more: roger-yang-skein-algebra-arcs p.7
Convention: diagrams are sets of points of the surface, as for `MarkedSurface.IsCurveDiagram`, and `k` is any number, the sources using 0 and 1; the factor by which the rest of the diagram is multiplied in the skein algebra is not part of the relation. -/
def IsLoopRemoval (M K K' : Set S) (k : ℕ) : Prop :=
  ∃ P : Set S, P.encard = k ∧ _root_.MarkedSurface.IsLoopRemoval M K K' P

/-- The diagram `K` has an embedded **monogon** at a marked point: an arc of `K` from a marked
point `p` to itself is the boundary circle of a closed disc embedded in the surface, which
contains no other marked point and no other point of `K`.  Further arcs of `K` may end at `p`.  The
reduction (M) replaces such a diagram by zero.

See more: thurston-positive-basis-skein p.4
Convention: diagrams are sets of points of the surface, as for `MarkedSurface.IsCurveDiagram`. -/
def HasMonogon (M K : Set S) : Prop :=
  _root_.MarkedSurface.HasMonogon M K

end Published2.MarkedSurface
