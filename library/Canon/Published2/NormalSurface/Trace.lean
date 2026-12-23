/-
The pattern of arcs in which a surface meets the triangles of a triangulation.
-/
import Canon.Export.Knot.NormalPattern
import Canon.Published2.Triangulation.Carrier
import Mathlib.Topology.Path

/-!
# The trace of a surface on the 2-skeleton

A surface in general position to a triangulation misses the vertices and meets the edges in finitely
many points. If it meets the triangles in arcs only, as a disc or a normal surface does after
normalisation, then these points and arcs form a pattern, an `Export.ArcPattern`.

## Main definitions

* `IsTrace T S P τ`: `P` is the pattern in which `S` meets the triangles of `T`.
-/

namespace Published2.NormalSurface

variable {X : Type*} [TopologicalSpace X]

/-- The pattern `P` is the **trace of the subset** `S` of the triangulated space `X` on the
triangles of the triangulation `T`, with the points of `P` at the places `τ` on the edges. For a
surface `S` in a triangulated 3-manifold this says that it is in general position to the edges and
meets each triangle in disjoint arcs that end on its sides.

See more: lackenby-algorithms-3-manifold-theory p.12
Convention: `S` has no closed curve inside a triangle; the pattern records only the order of the points on an edge, from its lower to its higher vertex. -/
structure IsTrace (T : TriangulationB X) (S : Set X)
    (P : Export.ArcPattern T.complex.toPreAbstractSimplicialComplex)
    (τ : Finset (Fin T.numVertices) × ℤ → X) : Prop where
  /-- `S` misses the vertices. -/
  disjoint_vertex : ∀ v, Disjoint S (T.simplex {v})
  /-- `S` meets each edge in the points of the pattern. -/
  inter_edge : ∀ e ∈ T.complex, e.card = 2 → S ∩ T.simplex e = τ '' {x | x ∈ P.points ∧ x.1 = e}
  /-- Along an edge the points have the order that they have in the pattern. -/
  lt_of_lt : ∀ a b i j, a < b → ({a, b}, i) ∈ P.points → ({a, b}, j) ∈ P.points → i < j →
    Triangulation.barycentricCoord T (τ ({a, b}, i)) b <
      Triangulation.barycentricCoord T (τ ({a, b}, j)) b
  /-- In a triangle the component of `S` at a point on a side is an arc to the other end. -/
  arc : ∀ F ∈ T.complex, F.card = 3 → ∀ x ∈ P.points, x.1 ⊆ F →
    ∃ γ : Path (τ x) (τ (P.partner F x)), Function.Injective γ ∧
      Set.range γ = connectedComponentIn (S ∩ T.simplex F) (τ x)
  /-- There are no other components in a triangle. -/
  exists_arc : ∀ F ∈ T.complex, F.card = 3 → ∀ q ∈ S ∩ T.simplex F, ∃ x ∈ P.points, x.1 ⊆ F ∧
    q ∈ connectedComponentIn (S ∩ T.simplex F) (τ x)

end Published2.NormalSurface
