import Canon.Combinatorics.Multigraph.TuttePolynomial
import Canon.Lemmas.Links3.Surface.FlagCells

/-!
# Tree–cotree decompositions

A surface given by flags has a graph, made of its vertices and edges, and a dual graph, made of its
faces and of the edges between them.  A tree–cotree decomposition is a spanning tree of the graph
and a spanning tree of the dual graph without common edges.

## Main definitions

* `Published3.FlagSurface.graph` and `Published3.FlagSurface.dualGraph`: the two graphs.
* `Published3.FlagSurface.IsTreeCotree`: the tree–cotree decompositions.
-/

namespace Published3.FlagSurface

variable {Φ : Type*}

/-- The **graph** of a surface given by flags: all its vertices and edges.  An edge links the
vertices at its two ends.  Loops and multiple edges are possible.

See more: standard notion (D. Eppstein, Dynamic generators of topologically embedded graphs, 2003) -/
def graph (S : FlagSurface Φ) : Graph (S.Cell 0) (S.Cell 1) where
  vertexSet := Set.univ
  IsLink e v w := ∃ x, S.cellOf 1 x = e ∧ S.cellOf 0 x = v ∧ S.cellOf 0 (S.switch 0 x) = w
  isLink_symm := by
    refine fun _ _ => ⟨?_⟩
    rintro _ _ ⟨x, rfl, rfl, rfl⟩
    exact ⟨S.switch 0 x, cellOf_switch (by decide) x, rfl, by rw [S.switch_switch]⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ ⟨x, rfl, rfl, rfl⟩ ⟨y, hy, rfl, rfl⟩
    rcases cellOf_one_eq_iff.1 hy with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl (cellOf_switch (by decide) y)
    · exact Or.inr (by rw [S.switch_comm, cellOf_switch (by decide)])

/-- The **dual graph** of a surface given by flags: its vertices are the faces of the surface, and
its edges are the edges of the surface inside it.  An edge links the faces on its two sides.

See more: standard notion (D. Eppstein, Dynamic generators of topologically embedded graphs, 2003)
Convention: an edge on the boundary has a face on one side alone, and is no edge of the dual graph. -/
def dualGraph (S : FlagSurface Φ) : Graph (S.Cell 2) (S.Cell 1) where
  vertexSet := Set.univ
  IsLink e f g := ∃ x, S.switch 2 x ≠ x ∧
    S.cellOf 1 x = e ∧ S.cellOf 2 x = f ∧ S.cellOf 2 (S.switch 2 x) = g
  isLink_symm := by
    refine fun _ _ => ⟨?_⟩
    rintro _ _ ⟨x, hx, rfl, rfl, rfl⟩
    exact ⟨S.switch 2 x, (S.switch 2).injective.ne hx, cellOf_switch (by decide) x, rfl,
      by rw [S.switch_switch]⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro _ _ _ _ _ ⟨x, -, rfl, rfl, rfl⟩ ⟨y, -, hy, rfl, rfl⟩
    rcases cellOf_one_eq_iff.1 hy with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl (cellOf_switch (by decide) y)
    · exact Or.inr rfl
    · exact Or.inr (cellOf_switch (by decide) _)

open scoped Graph in
/-- A **tree–cotree decomposition** of a surface given by flags: a maximal forest `T` in its graph
and a maximal forest `C` in its dual graph that have no edge in common.  In a connected surface
these are a spanning tree and a spanning tree of the dual graph, the cotree.

See more: standard notion (D. Eppstein, Dynamic generators of topologically embedded graphs, 2003)
Convention: the surface may be disconnected, and may have a boundary. -/
structure IsTreeCotree (S : FlagSurface Φ) (T : Graph (S.Cell 0) (S.Cell 1))
    (C : Graph (S.Cell 2) (S.Cell 1)) : Prop where
  tree : Maximal (fun F => F ≤s S.graph ∧ F.IsAcyclic) T
  cotree : Maximal (fun F => F ≤s S.dualGraph ∧ F.IsAcyclic) C
  disjoint : Disjoint E(T) E(C)

end Published3.FlagSurface
