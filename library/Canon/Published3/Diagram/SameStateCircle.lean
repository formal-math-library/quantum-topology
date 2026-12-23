/-
Ends of strands that lie on one circle of a Kauffman state of a link diagram.
-/
import Canon.Diagram.Circle

/-!
# Lying on one circle of a state

A Kauffman state smooths every crossing of a link diagram in one of two ways, and turns the diagram
into disjoint circles.  Four ends of strands meet at every crossing, and each of them lies on one of
these circles.

## Main definition

* `Published3.sameStateCircle D s`: the equivalence relation of lying on one circle of the state
  `s`, on the ends of strands at the crossings of `D`.
-/

namespace Published3

/-- The equivalence relation of **lying on the same circle** of the Kauffman state `s`, on the ends
of strands at the crossings of the link diagram `D`: two ends are related when one is reached from
the other by running along arcs of the diagram and along the two arcs that replace a crossing, any
number of times.

See more: futer-kalfagianni-purcell-slopes p.2
See more: bar-natan-khovanov-2002 p.3
Convention: `s c` is `false` for the `A`-resolution of the crossing `c`, the 0-smoothing, and `true` for the `B`-resolution, the 1-smoothing; a component without crossings is a circle of every state, has no ends and does not occur. -/
def sameStateCircle (D : Diagram.PD) (s : D.State) : Setoid D.Dart := D.circleSetoid s

end Published3
