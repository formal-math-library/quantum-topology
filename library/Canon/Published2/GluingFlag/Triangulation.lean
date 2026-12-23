/-
The barycentric subdivision of a triangulation of a 3-manifold by glued tetrahedra.
-/
import Canon.Lemmas.Links2.GluingFlag.TruncatedSpace

/-!
# Barycentric subdivision of a triangulated 3-manifold

* `Published2.GluingFlag.subdividedTriangulation`: the barycentric subdivision of a partially ideal
  triangulation of a 3-manifold.
-/

noncomputable section

namespace Published2.GluingFlag

open scoped Manifold

/-- The barycentric subdivision of a partially ideal triangulation of a 3-manifold `M`, which is
again a partially ideal triangulation of `M`.  Every tetrahedron is divided into the 24 small
tetrahedra of its flags.  A small tetrahedron at an ideal vertex is truncated there, and its points
are moved along the segments that end at this vertex, so that the truncation triangles of the small
tetrahedra form those of the large ones.

See more: rst-traversing-three-manifold p.14 -/
def subdividedTriangulation {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] (T : PartiallyIdealTriangulation M) :
    PartiallyIdealTriangulation M where
  gluing := truncatedSubdivision T.gluing
  homeo := (truncatedHomeo T.gluing).trans T.homeo
  image_truncationTriangles := by
    rw [← T.image_truncationTriangles, ← image_largePiece (G := T.gluing), Set.image_image]
    rfl

end Published2.GluingFlag
