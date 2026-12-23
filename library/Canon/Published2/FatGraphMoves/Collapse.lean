import Canon.Published2.FatGraphMoves.Subgraph

/-!
# Collapses of fat graphs

Contracting the trees of a forest in a fat graph gives a fat graph on the same surface. The collapse
is recorded by the map of graphs, `Published2.GraphMap`, that sends the edges of the forest to
vertices.

## Main definitions

* `Published2.FatGraphMoves.IsForestCollapse f S`: the map `f` of fat graphs contracts the forest
  with the oriented links `S`, and may subdivide the other edges.
* `Published2.FatGraphMoves.IsEdgeCollapse f i`: the map `f` of fat graphs contracts the edge of the
  link `i` and changes no other edge.
-/

namespace Published2.FatGraphMoves

variable {V L W K : Type*} {Γ : FatGraph V L} {Δ : FatGraph W K}

/-- The map `f` from the fat graph `Γ` to the fat graph `Δ` contracts the trees of a forest of `Γ`,
that with the oriented links `S`, to vertices; it may subdivide the other edges. So `f` sends a link
to a vertex exactly when it lies in the forest, and runs over each link of `Δ` exactly once, in one
place of the path of one link. A vertex of `Δ` is either the image of a vertex or an inner vertex of
the path of a link, and two vertices of `Γ` have the same image only if a tree of the forest
contains both. The boundary walks of the faces of `Γ` become boundary walks of `Δ` when the links of
the forest are left out.

See more: R. C. Penner, The decorated Teichmüller space of punctured surfaces
Convention: in the source the other edges are not subdivided; the marks of faces that belong to the library's fat graphs play no role. -/
def IsForestCollapse (f : GraphMap Γ.toLinkGraph Δ.toLinkGraph) (S : Set L) : Prop :=
  IsContractible Γ.toLinkGraph ∅ S ∧ (∀ i, f.onEdge i = [] ↔ i ∈ S) ∧
    (∀ k, ∃! p : L × ℕ, (f.onEdge p.1)[p.2]? = some k) ∧
    (∀ w, (∃ x, f.onVertex x = w) ↔ ∀ i, w ∉ (f.onEdge i).dropLast.map Δ.target) ∧
    (∀ x y, f.onVertex x = f.onVertex y → y ∈ component Γ.toLinkGraph S x) ∧
    ∀ i n, (f.mapPath (List.iterate Γ.facePerm i n)).IsChain fun k k' => k' = Δ.facePerm k

/-- The map `f` from the fat graph `Γ` to the fat graph `Δ` contracts one edge, that of the link
`i`, to a vertex: it contracts the forest that has only this edge, and sends every other link to one
link. The edge joins two different vertices, because a loop is no forest.

See more: dfkls-jones-polynomial-graphs p.8
Convention: an edge that is a whole component may be contracted, to a vertex without links. -/
def IsEdgeCollapse (f : GraphMap Γ.toLinkGraph Δ.toLinkGraph) (i : L) : Prop :=
  IsForestCollapse f {i, Γ.reverse i} ∧ ∀ j, (f.onEdge j).length ≤ 1

end Published2.FatGraphMoves
