/-
The coordinates of the vertex links of a gluing of tetrahedra.
-/
import Canon.Topology.PiecewiseLinear.Pachner
import Mathlib.Algebra.Notation.Indicator

/-!
# The coordinates of a vertex link

A normal or octagonal almost normal surface in a space glued from tetrahedra is recorded by the
numbers of its pieces of the ten types in each tetrahedron: four triangles, three squares and three
octagons.  The link of a vertex consists of triangles only.

## Main definition

* `Published3.NormalSurface.vertexLinkCoordinates g v`: the coordinates of the link of the vertex
  `v`.
-/

namespace Published3.NormalSurface

/-- The **coordinates of the vertex link** of the vertex `v` of a gluing of tetrahedra: in each
tetrahedron one triangle at every corner that lies at `v`, and no squares and no octagons.

See more: schleimer-sphere-recognition-lies p.8; lackenby-algorithms-3-manifold-theory p.34
Convention: the coordinates of `TetrahedralGluing.HasPieceCoordinates`: first the triangles at the corners 0 to 3, then three squares and three octagons. For a point of the space that is no vertex all coordinates are zero. -/
noncomputable def vertexLinkCoordinates {τ : Type*} (g : TetrahedralGluing τ) (v : g.space) :
    τ × Fin 10 → ℕ := fun p =>
  Fin.append ({a : Fin 4 | g.vertex p.1 a = v}.indicator 1) (0 : Fin 6 → ℕ) p.2

end Published3.NormalSurface
