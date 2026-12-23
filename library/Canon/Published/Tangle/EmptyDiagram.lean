import Canon.Tangle.PlanarDiagram

/-!
# The empty tangle diagram

The empty tangle has no end points, no strands and no closed components. It is the identity of the
object `0` of the category of tangles, which is the unit of its tensor product. Its diagram has no
crossings; it is also the diagram of the empty link.

## Main definition

* `Published.Tangle.emptyDiagram`: the empty tangle diagram.
-/

namespace Published.Tangle

/-- The diagram of the empty tangle, the tangle from no points to no points without strands and
without closed components: a diagram without end points, crossings and circles.

See more: egno-tensor-categories p.46
See more: ohtsuki-problems-invariants p.8
Convention: a tangle diagram is given by its code `TangleB.PD`; the code without end points is that of a link diagram. -/
def emptyDiagram : TangleB.PD 0 0 where
  numCrossings := 0
  edge := id
  edge_edge := fun _ => rfl
  edge_ne := by decide
  oddOver := fun c => c.elim0
  loops := 0

end Published.Tangle
