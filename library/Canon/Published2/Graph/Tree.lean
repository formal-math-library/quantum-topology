import Canon.Published2.GraphMap.EdgePath

/-!
# Trees among the graphs with loops and multiple edges

## Main definitions

* `Published2.Graph.IsTree Γ`: the graph `Γ` is a tree.
-/

namespace Published2.Graph

variable {V L : Type*}

/-- The graph `Γ` is a **tree**: it has a vertex, an edge path joins any two of its vertices, and it
has no circuit, so that a reduced edge path which ends at the vertex where it starts has length
zero.

See more: Bays, Geometrische Gruppentheorie I (lecture notes, 2022-23), Definition 2.19; Forester,
Deformation and rigidity of simplicial group actions on trees, arXiv:math/0107008; Druţu and
Kapovich, Geometric Group Theory -/
structure IsTree (Γ : LinkGraph V L) : Prop where
  nonempty : Nonempty V
  exists_isEdgePath (x y : V) : ∃ p, IsEdgePath Γ x p y
  eq_nil {x : V} {p : List L} : IsEdgePath Γ x p x → IsReduced Γ p → p = []

end Published2.Graph
