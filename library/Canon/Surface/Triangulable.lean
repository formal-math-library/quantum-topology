import Canon.Surface.IdealTriangulation

/-!
# Triangulable surfaces

A surface is triangulable when it admits an ideal triangulation in the sense of Frohman,
Kania-Bartoszynska and Lê: finitely many ideal triangles with all their sides glued in pairs,
and a homeomorphism from the glued space onto the surface.

## Main definitions

* `Surface.IsTriangulable S`: the space `S` admits an ideal triangulation without boundary
  edges.
-/

namespace Surface

/-- A space `S` is *triangulable* when it admits an ideal triangulation: finitely many ideal
triangles, a pairing of all their sides, each side being glued to exactly one other side, and a
homeomorphism from the glued space onto `S`. No simplicial condition is imposed: two sides of
one triangle may be glued to each other.

See more: fkl-unicity p.16
Convention: the ideal triangulations are those of `Surface.IdealTriangulation` without boundary
edges, which are the edges that are a side only once; the faces and the edges are indexed by
types of the lowest universe. The family of triangles may be empty, so that the empty space is
triangulable. -/
def IsTriangulable (S : Type*) [TopologicalSpace S] : Prop :=
  ∃ (F E : Type) (T : IdealTriangulation S F E), ∀ e, ¬ T.IsBoundaryEdge e

end Surface
