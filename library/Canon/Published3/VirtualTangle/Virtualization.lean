/-
Turning a crossing into a virtual one, and removing a kink.
-/
import Canon.Published3.VirtualTangle.MoveFaces
import Canon.Published3.VirtualTangle.Wire

/-!
# Crossing virtualization and the removal of kinks

A real crossing of a virtual tangle diagram can be turned into a virtual one, which means that it is
forgotten.  At a kink this is the first Reidemeister move, since a kink with a virtual crossing can
be pulled tight.

## Main definitions

* `Published3.VirtualTangleDiagram.virtualize`: a diagram with one crossing turned into a virtual
  one.
* `Published3.VirtualTangleDiagram.IsKinkRemoval`: a kink is removed from a diagram.
-/

namespace Published3

namespace VirtualTangleDiagram

open BarNatan

variable {k : ℕ} (D : VirtualTangleDiagram k)

/-- The diagram of a single crossing, whose darts are joined to the ends in their order. -/
def singleCrossing (oddOver : Bool) : VirtualTangleDiagram 4 :=
  ⟨1, ArcDiagram.radial 4, fun _ => oddOver⟩

/-- The diagram of a virtual crossing: there is no crossing, and opposite ends are joined. -/
def virtualCrossing : VirtualTangleDiagram 4 where
  numCrossings := 0
  arcs := { pair := Sum.map (fun i => i + 2) id, loops := 0 }
  oddOver := Fin.elim0

/-- **Crossing virtualization**: the real crossing `c` of the diagram `D` is turned into a virtual
one. The two strands pass each other there as before, but it no longer counts which of them is over;
in the Gauss diagram an arrow is erased.  The other crossings stay, in the same order.

See more: goussarov-polyak-viro-virtual p.7 -/
def virtualize (c : Fin D.numCrossings) : VirtualTangleDiagram k :=
  wire D.arcs fun i => if i = c then virtualCrossing else singleCrossing (D.oddOver i)

/-- **Removing a kink** by the first Reidemeister move: the diagram `D` has a kink at the corner
`x`, and `D'` is a record of the diagram without it.  The crossing disappears, and the small loop
becomes a part of the strand.  Since a kink with a virtual crossing can be pulled tight, this is the
diagram in which the crossing of the kink has been turned into a virtual one.

See more: goussarov-polyak-viro-virtual p.3
Convention: the crossings of `D'` may be numbered in any way. -/
def IsKinkRemoval (x : D.Dart) (D' : VirtualTangleDiagram k) : Prop :=
  D.IsKink x ∧ D'.IsIso (D.virtualize x.1)

end VirtualTangleDiagram

end Published3
