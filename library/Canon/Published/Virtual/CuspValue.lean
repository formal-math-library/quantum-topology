/-
The values of the cusps in a state of an oriented virtual link diagram.
-/
import Canon.Virtual.ArrowPolynomial

/-!
# The values of the cusps of a state

In a state of an oriented virtual link diagram a classical crossing that is smoothed against the
orientation leaves a cusp on each of its two arcs.  On a loop of the state the cusps separate
stretches that are run through alternately along and against the orientation of the diagram.  This
gives each cusp a sign, and half the sum of the signs on a loop is, up to sign, its arrow number.

## Main definition

* `Published.Virtual.cuspValue`: the value of a state at an end of a strand at a crossing.
-/

namespace Published.Virtual

open _root_.Virtual

/-- The value at the dart `e` of a state `s` of an oriented virtual link diagram.  Travel along the
loop of the state in the direction in which it arrives at the crossing at `e`; it leaves at the
partner of `e` under the smoothing.  If one of these darts points into the crossing and the
other one out of it, there is no cusp and the value is `0`.  Otherwise there is a cusp, and the loop
runs along the orientation of the diagram on one of the two edges and against it on the other one.
The value is `1` if the cusp points to the left, and `-1` if it points to the right, on the way from
the former edge to the latter.

See more: dye-kauffman-virtual-crossing-number p.3
Convention: a loop's edges are labelled `0` where it runs along the orientation of the diagram and `1` against it; a cusp counts `1` if it points to the left, `-1` if to the right, on the way from an edge labelled `0` to one labelled `1`. A dart without a cusp, to which the source gives no value, gets `0`. -/
def cuspValue (X : OrientedDiagram) (s : X.State) (e : X.code.Dart) : ℤ :=
  if X.orientation.out (X.smooth s e) = X.orientation.out e then
    (if X.orientation.out e then -1 else 1) * (if X.smooth s e = X.code.rot e then 1 else -1)
  else 0

end Published.Virtual
