/-
The germ of a face of an ideal triangulation at one of its corners.
-/
import Canon.Surface.IdealTriangulation

/-!
# The corners of a face, seen in the surface

The three vertices of a face of an ideal triangulation are missing from the surface.  A corner of
the face is seen there through the points of the face which are close to the missing vertex.

## Main definitions

* `ComplementaryLemmas.cornerGerm T f j`: the germ of the face `f` at its corner `j`.
-/

open Topology Surface

namespace ComplementaryLemmas

/-- The *germ* of the face `f` of an ideal triangulation at its corner `j`: the filter of the
subsets of the surface which contain all points of the face close enough to its missing vertex
`j`.  (The vertex `j` of the triangle is the point of barycentric coordinates `Pi.single j 1`.)
For two germs, `cornerGerm T f j ≤ cornerGerm T' f' j'` says that the points of the face `f` of
`T` close to its vertex `j` are points of the face `f'` of `T'` close to its vertex `j'`. -/
def cornerGerm {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)
    (f : F) (j : Fin 3) : Filter S :=
  Filter.map (T.faceMap f) (Filter.comap Subtype.val (𝓝 (Pi.single j 1)))

end ComplementaryLemmas
