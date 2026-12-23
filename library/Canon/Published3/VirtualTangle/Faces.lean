/-
The faces of a virtual tangle diagram.
-/
import Canon.Published3.VirtualTangle.Diagram

/-!
# The faces of a virtual tangle diagram

The crossings of a virtual tangle diagram and the arcs between them form a graph in which the ends
of arcs at every crossing have a cyclic order, and so does the boundary of the disk, when the
outside of the disk is shrunk to one more vertex.  Such a graph with cyclic orders is a
combinatorial map: it cuts a closed surface into faces.

## Main definitions

* `Published3.VirtualTangleDiagram.numFaces`: the number of faces.
-/

namespace Published3.VirtualTangleDiagram

variable {k : ℕ}

/-- The **number of faces** of a virtual tangle diagram, regarded as a combinatorial map.  Its
vertices are the crossings and, if there are ends, the outside of the disk shrunk to a point; its
edges are the arcs between them; and the ends of arcs at a vertex are ordered cyclically, the darts
of a crossing counterclockwise and the ends of the diagram clockwise, which is counterclockwise when
seen from the outside of the disk.  The boundary of a face is run through by following an arc to its
other end and passing on to the next end of an arc at the same vertex, so that the faces are the
cycles of this permutation of the ends of arcs.

See more: standard textbooks
Convention: the disk is closed by one more vertex, at which its ends meet; closed curves without crossings are no part of the map, and a diagram without ends and crossings has no face. -/
def numFaces (D : VirtualTangleDiagram k) : ℕ :=
  D.arcs.numFaces

end Published3.VirtualTangleDiagram
