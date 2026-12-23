import Canon.Diagram.Basic

/-!
# The dual of a Kauffman state

A state of a link diagram smooths every crossing in one of two ways. Its dual state smooths every
crossing in the other way. The circles of a state and those of its dual are the two parts of the
boundary of a surface with one saddle at each crossing; capped off, it is the Turaev surface of
the state.

## Main definitions

* `Published.LinkDiagram.dualState s`: the dual of the state `s`.
-/

namespace Published.LinkDiagram

open Diagram

/-- The **dual state** `ŝ` of a state `s` of a link diagram: the state that resolves every
crossing by the smoothing which `s` does not use there, so `ŝ` has the `B`-smoothing where `s` has
the `A`-smoothing, and the `A`-smoothing where `s` has the `B`-smoothing.

See more: dfkls-jones-polynomial-graphs p.5
Convention: as in `Diagram.PD.smooth`, a state has the value `true` at the crossings that get the `B`-smoothing and `false` at those that get the `A`-smoothing. -/
def dualState {D : PD} (s : D.State) : D.State := fun c => !s c

end Published.LinkDiagram
