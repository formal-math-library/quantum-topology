/-
The double branched cover of a surface with an ideal triangulation.
-/
import Canon.Surface.IdealTriangulation
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Defs
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.LocallyConstant.Basic

/-!
# The double branched cover of a triangulated surface

An ideal triangulation of a surface has a dual graph: it has one vertex inside every face, the
barycentre, and one edge across every edge of the triangulation, made of the segments that join
the barycentres of the adjacent faces to the midpoint of that edge.  The surface has a
two-sheeted covering that is branched over the vertices of the dual graph and whose sheets are
exchanged along its edges; over one triangle it is a hexagon, mapped to the triangle by the
quotient by its central symmetry.

## Main definitions

* `Surface.idealTriangleBarycentre`: the barycentre of the ideal triangle.
* `Surface.IdealTriangulation.dualVertexSet`, `Surface.IdealTriangulation.dualGraph`: the
  vertices of the dual graph of an ideal triangulation, and the dual graph, as subsets of the
  surface.
* `Surface.IdealTriangulation.IsDoubleBranchedCover T π`: the map `π` to the surface is the
  double branched covering of the surface with the ideal triangulation `T`.
-/

namespace Surface

/-- The barycentre of the ideal triangle: the point whose three barycentric coordinates are
`1 / 3`. -/
noncomputable def idealTriangleBarycentre : idealTriangle :=
  ⟨fun _ => 1 / 3, ⟨fun _ => by norm_num, by norm_num [Fin.sum_univ_three]⟩,
    fun _ => by norm_num⟩

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The vertices of the dual graph of an ideal triangulation, as a subset of the surface: the
images of the barycentres of the triangles, one in the interior of every face. -/
def dualVertexSet : Set S :=
  Set.range fun f => T.faceMap f idealTriangleBarycentre

/-- The dual graph of an ideal triangulation, as a subset of the surface: the union over the
faces of the images of the three segments that join the barycentre of the triangle to the
midpoints of its sides.  The segment that ends on the side `k` consists of the points `x` with
`x k = x (k + 1)` and `x (k + 2) ≤ x k`.  The two segments that end on the two sides of an
interior edge make up the edge of the graph across that edge of the triangulation, which they
meet at its midpoint only. -/
def dualGraph : Set S :=
  {s | ∃ (f : F) (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = (x : Fin 3 → ℝ) (k + 1) ∧
    (x : Fin 3 → ℝ) (k + 2) ≤ (x : Fin 3 → ℝ) k ∧ T.faceMap f x = s}

/-- The map `π` from a space `Y` to the surface `S` is the *double branched covering* of `S`
with its ideal triangulation `T`: the two-sheeted covering of `S` that is branched over the
vertices of the dual graph `Γ†` of `T` and whose two sheets are exchanged along every edge of
`Γ†`.

Let `B = T.dualVertexSet` be the set of the vertices of `Γ† = T.dualGraph`, one in every face.

* Over the complement of `B` the map `π` is a covering map, and exactly two points of `Y` lie
  over every point outside `B`.
* Exactly one point of `Y` lies over every point of `B`, and `π` is a closed map, so that the
  two sheets come together over `B`: these are the branch points.
* The points of `Y` that do not lie over `Γ†` carry a locally constant label in `ℤ/2` which
  tells apart the two points over every point, and every point over `Γ†` is a limit of points
  with the label `0` and of points with the label `1`: the two sheets are exchanged across
  `Γ†`, whose edges are the branch cuts.  In the source the covering is given by the class `φ`,
  the intersection number with `Γ†` modulo `2`; here the labelling of the sheets off `Γ†` takes
  its place.

The sets `B̂` and `Â` of the source are the preimages under `π` of `B` and of the union of the
boundary edges of `T`.

See more: korinman-stated-skein-survey p.19
Convention: a relation between a map and a triangulated surface, not a construction; the surface is the source's marked surface without its punctures, cut into ideal triangles (`Surface.IdealTriangulation`), boundary edges as boundary arcs; `φ` enters as the labelling of the sheets off `Γ†`. -/
def IsDoubleBranchedCover {Y : Type*} [TopologicalSpace Y] (π : C(Y, S)) : Prop :=
  IsCoveringMapOn π T.dualVertexSetᶜ ∧ IsClosedMap π ∧
    (∀ s ∉ T.dualVertexSet, (π ⁻¹' {s}).ncard = 2) ∧ (∀ s ∈ T.dualVertexSet, ∃! y, π y = s) ∧
    ∃ sheet : π ⁻¹' T.dualGraphᶜ → ZMod 2, IsLocallyConstant sheet ∧
      (∀ y y' : π ⁻¹' T.dualGraphᶜ, π y.1 = π y'.1 → sheet y = sheet y' → y = y') ∧
      ∀ y, π y ∈ T.dualGraph → ∀ i, y ∈ closure (Subtype.val '' (sheet ⁻¹' {i}))

end IdealTriangulation

end Surface
