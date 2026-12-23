import Canon.Jacobi.Operations

/-!
# The theta graph

The theta graph has two trivalent vertices, joined by three edges, and no legs.

## Main definition

* `Published2.JacobiDiagram.theta`: the theta graph.
-/

namespace Published2.JacobiDiagram

/-- The **theta graph**: the uni-trivalent graph that consists of two trivalent vertices joined by
three edges.  The cyclic orders at the vertices are those of the plane picture of the letter `θ`:
both are counterclockwise, so the three edges follow each other in opposite orders at the two
vertices.

See more: cdm-vassiliev-book p.214
See more: bar-natan-lawrence-rational-surgery-formula p.43
Convention: the half-edge `i` at one vertex is joined to the half-edge `-i` at the other, `i` being counted modulo three. -/
def theta : Jacobi.Diagram (Fin 2) Empty := Jacobi.Diagram.theta

end Published2.JacobiDiagram
