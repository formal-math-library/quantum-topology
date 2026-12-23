/-
Virtual knots: Gauss diagrams on one circle up to the Reidemeister moves on Gauss diagrams.
-/
import Canon.GaussDiagram.Reidemeister

/-!
# Virtual knots

A virtual knot diagram is a plane curve with classical crossings, which carry the information of
an upper and a lower branch, and virtual crossings, which carry none.  All that the classical
crossings record is the Gauss diagram of the curve, and the moves that involve virtual crossings
do not change it; the classical Reidemeister moves become the moves on Gauss diagrams.  So a
virtual knot is a Gauss diagram on one circle considered up to these moves, and the virtual knots
form the quotient of the set of Gauss diagrams on one circle.

## Main definitions

* `Virtual.VirtualKnot`: the type of virtual knots.
* `Virtual.VirtualKnot.ofDiagram`: the virtual knot of a Gauss diagram.
-/

namespace Virtual

/-- The type of oriented virtual knots: the Gauss diagrams on one circle, considered up to
renumbering of the arrows and the Reidemeister moves on Gauss diagrams.  The virtual knot of a
Gauss diagram is its class, and two Gauss diagrams have the same class exactly if a finite chain
of renumberings and moves, each in either direction, joins them.

See more: ohtsuki-problems-invariants p.37
See more: cdm-vassiliev-book p.35
Convention: a virtual knot diagram is recorded by its Gauss diagram, with one arrow for each classical crossing, from the upper to the lower branch, and nothing for a virtual crossing; the moves with virtual crossings keep it, and the classical moves are the moves on Gauss diagrams. -/
def VirtualKnot : Type :=
  Quot (GaussDiagramB.VirtualEquiv (n := 1))

/-- The virtual knot of a Gauss diagram on one circle: its class. -/
def VirtualKnot.ofDiagram (D : GaussDiagramB 1) : VirtualKnot :=
  Quot.mk _ D

end Virtual
