/-
Ends of strands that lie on one component of a link diagram.
-/
import Canon.Diagram.Component

/-!
# Lying on one component of a link diagram

At every crossing of a link diagram four ends of strands meet.  Joining opposite ends at each
crossing, and the two ends of each arc, separates all these ends into classes, one for each
component of the link that passes through a crossing.

## Main definition

* `Published3.sameComponent D`: the equivalence relation of lying on one component, on the ends of
  strands at the crossings of `D`.
-/

namespace Published3

/-- The equivalence relation of **lying on the same component** of the link, on the ends of strands
at the crossings of the link diagram `D`: two ends are related when one is reached from the other
by running along arcs of the diagram and straight across crossings, any number of times.

See more: hass-lagarias-pippenger-complexity p.8
Convention: the components are those of the link, joined across the vertices of the diagram, not the connected pieces of the graph; a component without crossings has no ends and does not occur. -/
def sameComponent (D : Diagram.PD) : Setoid D.Dart := D.componentSetoid

end Published3
