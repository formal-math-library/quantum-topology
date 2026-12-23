/-
The degree of a Jacobi diagram: half the number of its vertices.
-/
import Canon.Topology.Knot.FiniteType.JacobiDiagram

/-!
# The degree of a Jacobi diagram

A uni-trivalent graph `D` on `α` (`UniTrivalentGraph α`) is given by its half-edges, paired into
edges by `pair` and grouped into vertices by `rot`, the cyclic order at each vertex: the half-edges
at the vertex of `h` are `h`, `rot h` and `rot (rot h)`, which coincide at a univalent vertex and
are distinct at a trivalent one.

* `UniTrivalentGraph.vertices D` is the set of the vertices of `D`, each vertex being the set of
  the half-edges at it.
* `UniTrivalentGraph.jacobiDiagramDegree D` is the degree of `D`: the number of the vertices of
  `D`, univalent and trivalent together, divided by two.
-/

namespace UniTrivalentGraph

variable {α : Type*} (D : UniTrivalentGraph α)

/-- The vertices of the uni-trivalent graph `D`. A vertex is given by the set of the half-edges
at it: the half-edge `h` is at the vertex `{h, rot h, rot (rot h)}`, where `rot` is the cyclic
order. A univalent vertex has one half-edge and a trivalent vertex has three. -/
def vertices : Finset (Finset D.HalfEdge) :=
  Finset.univ.image fun h => {h, D.rot h, D.rot (D.rot h)}

/-- The degree of a Jacobi diagram: the number of the vertices of the uni-trivalent graph `D`,
the univalent and the trivalent ones counted together, divided by two. It is defined for every
uni-trivalent graph on `α`, strict or not, and in particular for a trivalent graph on the empty
1-manifold.

The division is that of natural numbers; a uni-trivalent graph has an even number of vertices,
so nothing is rounded.

See more: habiro-claspers p.69
See more: ohtsuki-problems-invariants p.26 -/
def jacobiDiagramDegree : ℕ :=
  D.vertices.card / 2

end UniTrivalentGraph
