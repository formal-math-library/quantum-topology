/-
The Mercedes-Benz diagram.
-/
import Canon.Jacobi.TangleInsertion

/-!
# The Mercedes-Benz diagram

The Mercedes-Benz diagram is the closed Jacobi diagram with a single trivalent vertex, joined to
three points of the Wilson loop.

## Main definitions

* `Published2.JacobiDiagram.mercedesBenz`: the diagram.
* `Published2.JacobiDiagram.mercedesBenzClass k`: its class in the space of closed diagrams.
-/

noncomputable section

namespace Published2.JacobiDiagram

/-- The **Mercedes-Benz diagram** `t₁`: the closed Jacobi diagram with one trivalent vertex, from
which three legs go to three points of the Wilson loop. The cyclic order of the legs at the vertex
is the order in which the loop meets their ends.

See more: standard textbooks
See more: cdm-vassiliev-book p.216 -/
def mercedesBenz : Jacobi.TangleDiagram Unit := Jacobi.mercedesDiagram

/-- The **class of the Mercedes-Benz diagram** in the space of closed Jacobi diagrams, the
diagrams on a Wilson loop modulo the relations AS, IHX and STU.

See more: cdm-vassiliev-book p.216
Convention: the coefficients are any commutative ring, the rational numbers in the source. -/
def mercedesBenzClass (k : Type*) [CommRing k] : Jacobi.ClosedSpace k :=
  Jacobi.TangleSpace.of k _ mercedesBenz

end Published2.JacobiDiagram
