import Canon.Topology.Knot.Virtual.Link

/-!
# The virtual link of a Gauss diagram, and virtual knots

A virtual link is a class of Gauss diagrams on several circles under isomorphism and the
Reidemeister moves on Gauss diagrams (`VirtualLink`).  A virtual knot is the case of one circle.

## Main definitions

* `Published3.GaussDiagram.toVirtualLink`: the virtual link of a Gauss diagram.
* `Published3.IsVirtualKnot`: a virtual link has one component.
-/

namespace Published3

/-- The virtual link of a Gauss diagram `A`: the class of `A` under isomorphism and the three
Reidemeister moves on Gauss diagrams.

See more: goussarov-polyak-viro-virtual p.4
See more: goussarov-polyak-viro-virtual p.7
See more: goussarov-polyak-viro-virtual p.4 -/
def GaussDiagram.toVirtualLink (A : LinkGaussDiagram) : VirtualLink :=
  Quot.mk _ A

/-- The virtual link `V` is a virtual knot: it is represented by a Gauss diagram on one circle.

See more: goussarov-polyak-viro-virtual p.7
See more: goussarov-polyak-viro-virtual p.7
See more: goussarov-polyak-viro-virtual p.4 -/
def IsVirtualKnot (V : VirtualLink) : Prop :=
  ∃ A : LinkGaussDiagram, A.numCircles = 1 ∧ GaussDiagram.toVirtualLink A = V

end Published3
