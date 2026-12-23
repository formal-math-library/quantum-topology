/-
The degree of a Jacobi diagram as half the number of its vertices (Habiro, Ohtsuki).
-/
import Canon.Topology.Knot.FiniteType.JacobiDiagram

/-!
# The degree of a Jacobi diagram

A uni-trivalent graph on a 1-manifold has vertices of valence one and three.  Its degree is half
of the number of all its vertices.  It is defined for every uni-trivalent graph, whether strict
or not, and so also for trivalent graphs on the empty 1-manifold.

## Main definitions

* `UniTrivalentGraph.vertexFinset D`: the vertices of `D`, as sets of half-edges.
* `UniTrivalentGraph.diagramDegree D`: the degree of `D`.
-/

namespace UniTrivalentGraph

variable {α : Type*} (D : UniTrivalentGraph α)

/-- The vertices of the uni-trivalent graph `D`, each given as the set of the half-edges at it:
the orbit of a half-edge under the cyclic order `rot`, which has one element at a univalent
vertex and three at a trivalent vertex. -/
def vertexFinset : Finset (Finset D.HalfEdge) :=
  Finset.univ.image fun h => {h, D.rot h, D.rot (D.rot h)}

/-- The degree of the uni-trivalent graph (Jacobi diagram) `D` on `α`: half of the number of all
its vertices, the univalent and the trivalent ones counted together.  It is defined for every
uni-trivalent graph, strict or not, in particular for a trivalent graph on the empty
1-manifold.

See more: habiro-claspers p.69
See more: ohtsuki-problems-invariants p.26
See more: habiro-claspers p.69
See more: ohtsuki-problems-invariants p.26 -/
def diagramDegree : ℕ :=
  D.vertexFinset.card / 2

end UniTrivalentGraph
