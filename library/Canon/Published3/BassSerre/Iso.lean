/-
Isomorphisms of graphs of groups.
-/
import Canon.Published3.BassSerre.NormalWord

/-!
# Isomorphisms of graphs of groups

An isomorphism of graphs of groups consists of an isomorphism of the graphs and of isomorphisms of
the groups, which are compatible with the homomorphisms of the groups of the edges up to
conjugation.

## Main definitions

* `Published3.BassSerre.Iso Γ Γ'`: the isomorphisms of graphs of groups.
-/

universe u

namespace Published3.BassSerre

/-- An **isomorphism of graphs of groups**.  It consists of an isomorphism of the graphs, which may
reverse the orientation of some edges, and of isomorphisms of the groups of the vertices and edges.
Moreover there is an element `δ` of a group of `Γ'` for every edge `y` of `Γ` with a direction.  The
isomorphisms take the homomorphism from the group of `y` to the group of the vertex where `y` begins
to the corresponding homomorphism for `Γ'`, followed by the conjugation by `δ`.

See more: standard notion (H. Bass, Covering theory for graphs of groups, §2)
Convention: edges are oriented, and an isomorphism may reverse them. The conjugating elements are those of the source for the edges; its elements of the path group for the vertices, which only move base points, are left out. -/
structure Iso (Γ Γ' : BassSerre.GraphOfGroups.{u}) where
  /-- The bijection of the vertices. -/
  vertex : Γ.V ≃ Γ'.V
  /-- The bijection of the edges. -/
  edge : Γ.E ≃ Γ'.E
  /-- The orientation of the edge is kept. -/
  isOriented : Γ.E → Bool
  /-- The isomorphisms of the groups of the vertices. -/
  vertexIso : ∀ v, Γ.vertexGroup v ≃* Γ'.vertexGroup (vertex v)
  /-- The isomorphisms of the groups of the edges. -/
  edgeIso : ∀ e, Γ.edgeGroup e ≃* Γ'.edgeGroup (edge e)
  /-- The elements for the conjugations. -/
  δ : ∀ d : Γ.E × Bool, Γ'.vertexGroup (source (edge d.1, d.2 == isOriented d.1))
  /-- The isomorphisms are compatible with the homomorphisms of the groups of the edges. -/
  map_edgeHom : ∀ (d : Γ.E × Bool) (c : Γ.edgeGroup d.1),
    (⟨vertex (source d), vertexIso _ (edgeHom d c)⟩ : Σ v, Γ'.vertexGroup v) =
      ⟨source (edge d.1, d.2 == isOriented d.1),
        δ d * edgeHom (edge d.1, d.2 == isOriented d.1) (edgeIso d.1 c) * (δ d)⁻¹⟩

end Published3.BassSerre
