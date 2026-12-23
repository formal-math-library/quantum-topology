/-
The states of an oriented virtual link diagram as splicings with valued cusps.
-/
import Canon.Published.Virtual.CuspValue

/-!
# The states of the arrow polynomial as splicings

A state of an oriented virtual link diagram is a picture of closed loops with cusps. It is given by
the pairing of the ends of strands at each crossing, which says how a loop goes on from there, and
by the value of the cusp that the loop meets on the way, if there is one. At a virtual crossing the
loops go straight on. At a classical crossing there are two possibilities: the smoothing along the
orientation, without cusps, and the one against it, with a cusp on each of its two arcs.

## Main definition

* `Published.Virtual.IsStateSplice`: a pairing of the ends with integer values is that of a state.
-/

namespace Published.Virtual

open _root_.Virtual

/-- The permutation `σ` of the ends of strands at the crossings and the integers `w` at these ends
are those of a state of the oriented virtual link diagram `X`: for some choice of one of the two
smoothings at each classical crossing, a loop that arrives at the end `e` of a crossing leaves it at
`σ e`, and `w e` is the value of the cusp that it passes there, or `0` if there is no cusp.

See more: dye-kauffman-virtual-crossing-number p.1
See more: dye-kauffman-virtual-crossing-number p.3
Convention: a state is recorded by how its loops pass the crossings and by the values `1` and `-1` of their cusps, as in `Published.Virtual.cuspValue`. -/
def IsStateSplice (X : OrientedDiagram) (σ : Equiv.Perm X.code.Dart) (w : X.code.Dart → ℤ) : Prop :=
  ∃ s : X.State, σ = X.smoothPerm s ∧ w = cuspValue X s

end Published.Virtual
