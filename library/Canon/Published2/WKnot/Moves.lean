/-
The moves of diagrams of long w-knots.
-/
import Canon.WKnot.GaussDiagram

/-!
# The moves of long w-knot diagrams

Two diagrams show the same long w-knot if a chain of moves leads from one to the other.  Planar
diagrams are recorded by their Gauss diagrams, on which the virtual moves and the mixed move
change nothing, so that four kinds of moves remain.

## Main definitions

* `Published2.WKnot.IsMove G G'`: the Gauss diagrams `G` and `G'` differ by one move.
-/

namespace Published2.WKnot

open _root_.WKnot

/-- The Gauss diagram `G'` is obtained from the Gauss diagram `G` of a long w-knot by one of the
moves whose equivalence classes are the long w-knots:

* the spun first Reidemeister move turns over a kink, an arrow with neighbouring ends;
* the second Reidemeister move removes two arrows of opposite signs with neighbouring tails and
  neighbouring heads;
* the third Reidemeister move exchanges the neighbouring ends on each side of a triangle of arrows;
* overcrossings commute: two neighbouring tails are exchanged.

A kink may not be removed, and two neighbouring heads may not be exchanged: the first Reidemeister
move and the relation that undercrossings commute are not imposed.

See more: bar-natan-dancso-w-knotted-i p.22
See more: bar-natan-dancso-w-knotted-i p.23
Convention: moves are read on Gauss diagrams whose arrows are numbered in the order of their tails, so renumbering and the virtual and mixed moves change nothing; the second Reidemeister move is taken in the direction that removes crossings. -/
def IsMove (G G' : LongGaussDiagram) : Prop :=
  R1sMove G G' ∨ R2Move G G' ∨ R3Move G G' ∨ OCMove G G'

instance (G G' : LongGaussDiagram) : Decidable (IsMove G G') := by
  unfold IsMove
  infer_instance

end Published2.WKnot
