/-
The triangulation of a cusp of an ideal triangulation.
-/
import Canon.ThreeDIndex.CuspTriangulation

/-!
# The triangulation of a cusp

Truncating the tetrahedra of an ideal triangulation leaves a triangle at each of their vertices.
The gluings of the faces of the tetrahedra glue the sides of these triangles in pairs, so the
triangles at a cusp make up a triangulated surface.  As for the other triangulated surfaces of this
library, the triangulation is a labelling of the sides of its triangles by its edges: two sides with
the same label are glued, and `Surface.ClosedRealization` is the surface.  The vertices of this
triangulation are the `TuraevViro.GluedTetrahedra.CuspVertex` at the cusp.

## Main definitions

* `Published2.cuspTriangulation`: the triangulation of a cusp.
-/

namespace Published2

open TuraevViro

/-- The vertices of a tetrahedron other than `a`, so ordered that `a` followed by them is even.
They number the corners of the triangle that is cut off at `a`. -/
def CuspTriangulation.slot : Fin 4 → Fin 3 → Fin 4 :=
  ![![1, 2, 3], ![0, 3, 2], ![0, 1, 3], ![0, 2, 1]]

open CuspTriangulation

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (h : T.Cusp)

/-- One gluing step on the sides of the triangles at the cusp `h`.  The side `k` of the triangle
`(t, a)` at the vertex `a` of `t` runs from the corner `k` to the corner `k + 1`, so it lies in the
face of `t` opposite to the vertex `slot a (k + 2)`.  The gluing map of a face takes the triangle
sides in the first side of the face to those in its second side. -/
def CuspTriangulation.SideStep (p q : {x : T.Tet × Fin 4 // T.cuspAt x.1 x.2 = h} × Fin 3) : Prop :=
  ∃ f : T.Face, T.side (f, false) = (p.1.1.1, slot p.1.1.2 (p.2 + 2)) ∧
    T.side (f, true) = (q.1.1.1, slot q.1.1.2 (q.2 + 2)) ∧ T.perm f p.1.1.2 = q.1.1.2

/-- The **triangulation of the cusp** `h` of an ideal triangulation.  Its triangles are the
truncation triangles `(t, a)` at the vertices `a` of the tetrahedra `t` that lie at this cusp.  Its
edges are the sides of these triangles, glued in pairs by the gluings of the faces of the
tetrahedra.  The value at a triangle and `k` is the edge on which the side `k` of the triangle lies.

See more: purcell-hyperbolic-knot-theory p.86
Convention: the classes of vertices are the cusps when all vertices are ideal; the corners of a triangle are numbered in positive order, so for oriented gluings (`IsOrientedIdeal`) two glued sides run in opposite directions, as in `Surface.ClosedRealization`. -/
def cuspTriangulation (x : {x : T.Tet × Fin 4 // T.cuspAt x.1 x.2 = h}) (k : Fin 3) :
    Quot (SideStep T h) :=
  Quot.mk _ (x, k)

end Published2
