/-
The edges of a triangulation given by a gluing of tetrahedra.
-/
import Canon.Topology.ThreeManifold.TuraevViro.Coloring

/-!
# The edges of a triangulation

In a triangulation by glued tetrahedra several edges of tetrahedra may become one edge.

## Main definition

* `Published3.TriangulationEdge g`: the edges of the triangulation given by the gluing `g`.
-/

namespace Published3

/-- The **edges** of a triangulation given by a gluing of tetrahedra: the classes of the edges of
its tetrahedra, where an edge of a face lies in one class with the edge of the partner face to which
the gluing of the two faces carries it.

See more: rst-traversing-three-manifold p.12 -/
def TriangulationEdge {τ : Type*} (g : TetrahedralGluing τ) : Type _ :=
  g.Edge

end Published3
