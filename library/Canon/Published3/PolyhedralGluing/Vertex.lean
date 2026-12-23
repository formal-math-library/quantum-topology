/-
The vertices of the space glued from polyhedra.
-/
import Canon.Published3.PolyhedralGluing.Basic

/-!
# The vertices of a gluing of polyhedra

When faces of polyhedra are glued in pairs, their corners are identified.  This file gives the
vertices of the glued space as classes of darts.

## Main definitions

* `Published3.PolyhedralGluing.Vertex`: the vertices of the glued space.
* `Published3.PolyhedralGluing.vertexOf`: the vertex at which a dart starts.
-/

namespace Published3.PolyhedralGluing

variable {D : Type*} [Finite D] (G : PolyhedralGluing D)

/-- Two darts start at the same vertex of the glued space.  The side after `flip d` starts where `d`
does, at the same vertex of the polyhedron, and so does the side after `glue d` when the face of `d`
is glued.  These steps generate the relation. -/
def startSetoid : Setoid D :=
  Relation.EqvGen.setoid fun d e =>
    e = G.next (G.flip d) ∨ G.glue d ≠ d ∧ e = G.next (G.glue d)

/-- The **vertices** of the space that arises from a gluing of polyhedra: the vertices of the
polyhedra, two of them being the same if the gluing of the faces identifies them.  A vertex is given
by the set of the darts that start there.

See more: thurston-gt3m-notes p.11
Original citation: Lando, Zvonkin, Graphs on Surfaces and Their Applications.
See more: standard notion (Damiand, Combinatorial Maps, CGAL User Manual, Section Cells as Sets of Darts)
Convention: if no faces are glued, these are the vertices of the polyhedra. -/
def Vertex : Type _ :=
  Quotient G.startSetoid

/-- The **vertex at which a dart starts**, in the space that arises from a gluing of polyhedra.

Original citation: Lando, Zvonkin, Graphs on Surfaces and Their Applications.
See more: standard notion (Damiand, Combinatorial Maps, CGAL User Manual, Section Cells as Sets of Darts; The
CGAL Project, CGAL User Manual: Generalized Maps)
Convention: a dart runs along its edge with its face on the left. -/
def vertexOf (d : D) : G.Vertex :=
  Quotient.mk G.startSetoid d

end Published3.PolyhedralGluing
