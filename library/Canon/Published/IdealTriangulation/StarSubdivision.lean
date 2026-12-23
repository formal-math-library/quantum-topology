/-
The star subdivision of an ideal triangulation at an interior point of a face.
-/
import Canon.Lemmas.Links.IdealTriangulation.StarFaceMap

/-!
# Star subdivision of a face

Joining an interior point of a face of a triangulated surface to the three corners of the face cuts
it into three triangles. For ideal triangulations, where the vertices do not belong to the surface,
this triangulates the surface without that point.

* `Published.IdealTriangulation.starSubdivision`: the subdivided ideal triangulation.
-/

noncomputable section

namespace Published.IdealTriangulation

open Surface

variable {S F E : Type*} [TopologicalSpace S]

/-- The *star subdivision* of the ideal triangulation `T` of a surface `S` at the point with
barycentric coordinates `x`, all positive, in the interior of the face `f`: the point is joined to
the three corners of `f`, which cuts `f` into three triangles, and the other faces and all edges
remain. It is an ideal triangulation of `S` without this point, which becomes a new vertex, and it
has two more faces and three more edges than `T`.

The characteristic maps of its faces are `Published.IdealTriangulation.starFaceMap`.

See more: bonahon-wong-representations-III p.22
Convention: vertices do not belong to the triangulated surface, so a triangulation of a closed surface is given here as an ideal triangulation of the complement of its vertices, and the new vertex is taken away too. -/
def starSubdivision (T : Surface.IdealTriangulation S F E) (f : F) (x : InteriorPoint) :
    Surface.IdealTriangulation {s // s ≠ T.faceMap f x.1} ({g // g ≠ f} ⊕ Fin 3) (E ⊕ Fin 3) where
  side := starSide T.side f
  finite_faces := haveI := T.finite_faces; inferInstance
  side_surjective := starSide_surjective T.side_surjective f
  side_le_two := sideLeTwo_starSide T.sideLeTwo f
  toHomeomorph := IdealRealization.homeomorphOfIsQuotientMap _ (isQuotientMap_starFaceMap T f x)
    fun p q => Subtype.ext_iff.trans (starFaceMap_eq_starFaceMap_iff T f x p q)

end Published.IdealTriangulation
