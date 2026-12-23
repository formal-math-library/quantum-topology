/-
Long knot diagrams.
-/
import Canon.Published3.VirtualTangle.Wire

/-!
# Long knot diagrams

A long knot is a curve in space that runs from minus infinity to infinity and is straight far away.
Its diagram, classical or virtual, is a tangle diagram with two ends and one strand.

## Main definitions

* `Published3.LongKnotDiagram`: long knot diagrams.
* `Published3.LongKnotDiagram.trivial`: the diagram of the straight line.
-/

namespace Published3

/-- A **long knot diagram**, classical or virtual: a virtual tangle diagram with two ends whose
skeleton is a single arc.  So one strand runs from the end `0` to the end `1`, passing each crossing
once over and once under, and there is no closed strand.

See more: goussarov-polyak-viro-virtual p.6
Convention: the strand is directed from the end `0` to the end `1`; only real crossings are recorded, with the arcs between them, so two diagrams that differ by another way of drawing virtual crossings are the same. -/
structure LongKnotDiagram extends VirtualTangleDiagram 2 where
  /-- The skeleton has no closed component: with its two ends it is a single arc. -/
  skeleton_loops : toVirtualTangleDiagram.skeleton.loops = 0

/-- The long knot diagram **without crossings**, the diagram of the straight line.

See more: standard textbooks -/
def LongKnotDiagram.trivial : LongKnotDiagram where
  numCrossings := 0
  arcs := { pair := Sum.map ![1, 0] id, loops := 0 }
  oddOver := Fin.elim0
  skeleton_loops := by decide

end Published3
