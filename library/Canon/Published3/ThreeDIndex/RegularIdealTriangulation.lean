/-
Regular ideal triangulations of ideal polyhedra.
-/
import Canon.Geometry.RegularTriangulation
import Canon.Hyperbolic.CanonicalDecomposition

/-!
# Regular ideal triangulations

In the Klein model a convex ideal polyhedron of hyperbolic 3-space is a Euclidean polyhedron with
its vertices on the unit sphere, and its ideal triangulations are the triangulations of the
configuration of these vertices.

## Main definitions

* `Published3.IsRegularIdealTriangulation P T`: regular ideal triangulations of a polyhedron.
-/

namespace Published3

open Hyperbolic

/-- `T` is a **regular ideal triangulation** of the convex ideal polyhedron with the vertices `P`:
the sets in `T` are the vertex sets of its ideal tetrahedra, and in the Klein model these are the
tetrahedra of a regular triangulation of the configuration of the vertices of the polyhedron.

See more: ghrs-1-efficient-triangulations p.34
Convention: the polyhedron may also be an ideal polygon in a plane; `T` then consists of triangles. -/
def IsRegularIdealTriangulation (P : Set (OnePoint ℂ)) (T : Set (Set (OnePoint ℂ))) : Prop :=
  Geometry.IsRegularTriangulation (kleinPoint '' P) (Set.image kleinPoint '' T)

end Published3
