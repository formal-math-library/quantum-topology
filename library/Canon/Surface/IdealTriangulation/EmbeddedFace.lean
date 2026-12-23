/-
Embedded faces of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation

/-!
# Embedded ideal triangles

A face of an ideal triangulation of a surface is the image of an ideal triangle under its
characteristic map, which is injective on the interior of the triangle but may glue two sides of
the triangle to each other.  The face is an embedded ideal triangle when this does not happen
and the triangle sits in the surface as a subspace.

## Main definitions

* `Surface.IdealTriangulation.IsEmbeddedFace T f`: the face `f` of the ideal triangulation `T`
  is an embedded ideal triangle.
-/

namespace Surface.IdealTriangulation

open Topology

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The face `f` of the ideal triangulation `T` is an *embedded ideal triangle*: the natural map
from its ideal triangle, the closed triangle without its three vertices, to the surface is an
embedding, that is, a homeomorphism onto its image.

The natural map is the characteristic map `T.faceMap f` of the face.  Its image `T.faceSet f` is
the closure in the surface of the open face, the image of the interior of the triangle.  The
map is always an embedding on the interior of the triangle; it is an embedding exactly when no
two sides of the triangle are glued to each other, so that the three sides of the face lie on
three different edges.

See more: abdiel-frohman-frobenius p.7; abdiel-frohman-frobenius p.7
Convention: the ideal triangle of a face is the triangle before gluing, `Surface.idealTriangle`, in the place of the completion of the open face for a path metric, and the natural map is the characteristic map of the face; surfaces with boundary, which the source does not consider, are allowed. -/
def IsEmbeddedFace (T : IdealTriangulation S F E) (f : F) : Prop :=
  IsEmbedding (T.faceMap f)

end Surface.IdealTriangulation
