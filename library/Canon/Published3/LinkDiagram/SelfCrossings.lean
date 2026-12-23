import Canon.Diagram.MixedCrossing

/-!
# Self-crossings of the components of a link diagram

A crossing of a link diagram is either mixed, between two components, or a self-crossing of one
component.

## Main definition

* `Published3.LinkDiagram.selfCrossings D i`: the self-crossings of the component `i`.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The **self-crossings** of the component `i` of a link diagram: the crossings at which `i` passes
over and also under.

Original citation: Lickorish, An Introduction to Knot Theory.
See more: standard notion (Elhamdadi–Hajij–Istvan, Framed knots, arXiv:1910.10257, Definition 3.1) -/
def selfCrossings (D : PD) (i : D.Component) : Finset D.Crossing :=
  Finset.univ.filter fun c => D.overComponent c = i ∧ D.underComponent c = i

end Published3.LinkDiagram
