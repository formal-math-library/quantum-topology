/-
The marked points at the corners of the faces of an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation

/-!
# The marked points at the corners of ideal triangles

The vertices of an ideal triangulation are the marked points of the surface.  The triangulated
surface does not contain them: its faces are triangles without their vertices.  A marked point is
found again as the limit of a face at one of its corners.

## Main definition

* `Published3.IsCornerPoint`: the marked point at a corner of a face.
-/

open Filter Topology

namespace Published3

/-- The point `p` of the surface `M` is the **marked point at the corner** `k` of the face `f` of an
ideal triangulation of `M` with the marked points `P`: the points of the triangle `f` tend to `p`
when they tend to its vertex `k`, which is missing from the triangle as `P` is from the triangulated
surface.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.73
See more: fomin-shapiro-thurston-triangulated-surfaces p.6
Convention: there is exactly one such point, and it is in `P`, when `M` is compact and Hausdorff and `P` is finite, as for the surfaces of the sources; in other spaces there may be none. -/
def IsCornerPoint {M F E : Type*} [TopologicalSpace M] {P : Set M}
    (T : Surface.IdealTriangulation ↥Pᶜ F E) (f : F) (k : Fin 3) (p : M) : Prop :=
  Tendsto (fun z => (T.faceMap f z : M)) (comap Subtype.val (𝓝 (Pi.single k 1 : Fin 3 → ℝ))) (𝓝 p)

end Published3
