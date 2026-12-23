import Canon.Lemmas.Jacobi.Vogel

/-!
# The tripod

The tripod is the uni-trivalent graph with a single trivalent vertex and three legs.  With its legs
numbered in the cyclic order at the vertex it is a diagram on three points, and its class modulo
AS and IHX is the unit of Vogel's algebra `Λ`.

## Main definitions

* `Published2.JacobiDiagram.tripod`: the tripod, as a graph.
* `Published2.JacobiDiagram.tripodClass R`: its class in the space of connected diagrams on three
  points.
-/

noncomputable section

namespace Published2.JacobiDiagram

/-- The **tripod**: the uni-trivalent graph that consists of one trivalent vertex and its three
legs.  The legs end at the three fixed points `0`, `1`, `2`, and the cyclic order of the half-edges
at the vertex is that of these points.

See more: standard textbooks
See more: cdm-vassiliev-book p.182
Convention: the legs are numbered `0`, `1`, `2` in the cyclic order at the vertex, the leg `i` being joined to the half-edge `i`. -/
def tripod : Jacobi.Diagram (Fin 1) (Fin 3) := Jacobi.Diagram.tripod

/-- The **class of the tripod** in the space `A(3 points)conn` of the connected diagrams on three
fixed points modulo AS and IHX.  It is the unit of Vogel's algebra `Λ`.

See more: ohtsuki-problems-invariants p.149
See more: cdm-vassiliev-book p.223
Convention: the coefficients are any commutative ring, the rational numbers in the sources; the legs `0`, `1`, `2` follow each other in the cyclic order at the vertex. -/
def tripodClass (R : Type*) [CommRing R] : Jacobi.connSubmodule R (Fin 3) :=
  ⟨tripod.cls R, Jacobi.Diagram.tripod_connected.cls_mem⟩

end Published2.JacobiDiagram
