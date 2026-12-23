/-
Barycentric coordinates in the tetrahedra of a triangulated space.
-/
import Canon.TuraevViro.GluedTetrahedra

/-!
# Barycentric coordinates in glued tetrahedra

A space triangulated by glued tetrahedra is a quotient of the disjoint union of its tetrahedra.
Each point of a tetrahedron has four barycentric coordinates, one for each vertex.  A point on a
face of the triangulation lies in the tetrahedra on both sides, and has the same coordinates in both
at the vertices that are glued.  Two points of one tetrahedron may be glued to each other, so a
point of the space can have several quadruples of coordinates in the same tetrahedron.

## Main definitions

* `ComparisonTheorems.IdealTriangulation.HasCoordinates T t x p`: the point `p` lies in the tetrahedron
  `t` and has the barycentric coordinates `x` there.
-/

open TuraevViro

namespace ComparisonTheorems.IdealTriangulation

/-- The point `p` of the triangulated space `M` lies in the tetrahedron `t` of the triangulation `T`
and has the *barycentric coordinates* `x 0`, `x 1`, `x 2`, `x 3` there: the quotient map from the
tetrahedra to `M` takes the point of `t` with these coordinates to `p`.  The coordinates are
non-negative and have the sum `1`; at an ideal vertex, where the corner of `t` is cut off, the
coordinate is at most `2 / 3`.

See more: rst-traversing-three-manifold p.11
See more: detcherry-kalfagianni-yang-tv-volume p.9
Convention: the corner at an ideal vertex is cut off where the barycentric coordinate is `2 / 3`. -/
def HasCoordinates {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M) (t : T.Tet)
    (x : Fin 4 → ℝ) (p : M) : Prop :=
  ∃ hx : x ∈ truncatedTetrahedron (T.ideal t), T.homeo (Quot.mk _ ⟨t, x, hx⟩) = p

end ComparisonTheorems.IdealTriangulation
