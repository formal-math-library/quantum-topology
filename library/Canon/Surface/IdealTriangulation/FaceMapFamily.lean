/-
The faces of an ideal triangulation as maps of one ideal triangle into the surface.
-/
import Canon.Surface.IdealTriangulation

/-!
# The characteristic maps of the faces, read on one ideal triangle

An ideal triangulation cuts its surface into ideal triangles.  The pieces are related to the
surface by the characteristic maps of the faces; this file reads all of them on one copy of the
ideal triangle.

## Main definitions

* `Surface.IdealTriangulation.IsFaceMapFamily T τ χ`: the maps `χ f : D → S` are the
  characteristic maps of the faces of the ideal triangulation `T` of `S`, read on the ideal
  triangle `D`: the natural projection of the disjoint union of the triangles onto `S`.
-/

namespace Surface

/-- The maps `χ f : D → S` are the *characteristic maps of the faces* of the ideal triangulation
`T` of `S`, read on the triangle `D`.  Here `D` is a space with an ideal triangulation `τ` that
has a single face and three edges, so that `D` is one ideal triangle with its three sides, none
of them glued; and for every face `f` of `T`, the map `χ f` sends the point of `D` with given
barycentric coordinates to the point of the face `f` with the same barycentric coordinates.  In
particular it sends the side `k` of `D` to the side `k` of the face `f`.

Taken together, the maps `χ f` are the natural projection `pr` onto `S` of the disjoint union of
the triangles, one for each face, out of which `S` is glued: the restriction of `pr` to the
triangle of the face `f` is `χ f`.  The pairs of sides that are glued are part of `T`.

See more: le-triangular p.29
Convention: each triangle of the disjoint union is read on one copy `D` of the ideal triangle, so the projection is given by one map for each face, fixed by the barycentric coordinates of `T`. -/
def IdealTriangulation.IsFaceMapFamily {S : Type*} [TopologicalSpace S] {F : Type*} {E : Type*}
    {D : Type*} [TopologicalSpace D] (T : IdealTriangulation S F E)
    (τ : IdealTriangulation D Unit (Fin 3)) (χ : F → D → S) : Prop :=
  ∀ (f : F) (x : idealTriangle), χ f (τ.faceMap () x) = T.faceMap f x

end Surface
