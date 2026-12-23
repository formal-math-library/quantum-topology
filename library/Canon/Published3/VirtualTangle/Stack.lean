/-
One virtual tangle diagram on top of another one.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Published3.VirtualTangle.Wire

/-!
# Stacking virtual tangle diagrams

Tangle diagrams in a square, with ends on the bottom and on the top edge, are composed by putting
one on top of the other.

## Main definition

* `Published3.VirtualTangleDiagram.stack`: the composite of two virtual tangle diagrams.
-/

namespace Published3.VirtualTangleDiagram

/-- The **vertical composite** of two virtual tangle diagrams in a square.  The diagram `D` has `a`
ends on the bottom edge and `b` ends on the top edge, and `E` has `b` ends on the bottom edge and
`c` ends on the top edge.  The diagram `E` is put on top of `D`, so that each end of `D` on its top
edge is joined to the end of `E` that is met there.  Closed curves may arise, and they are counted.
The crossings of the result are first those of `E` and then those of `D`.

See more: standard textbooks
Convention: the first argument is the upper diagram; the ends of a diagram in a square are numbered counterclockwise, those on the bottom edge from left to right and then those on the top edge from right to left. -/
def stack {a b c : ℕ} (E : VirtualTangleDiagram (b + c)) (D : VirtualTangleDiagram (a + b)) :
    VirtualTangleDiagram (a + c) :=
  wire (BarNatan.stackArcs a b c) (Fin.cons E (Fin.cons D finZeroElim))

end Published3.VirtualTangleDiagram
