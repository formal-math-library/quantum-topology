import Canon.Lemmas.Links2.Graph.GraphMap
import Canon.Published2.GraphMap.Strand

/-!
# Subdivision of a graph along a map

If the edges of a graph are cut into the strands of a map, the map takes edges to edges.

## Main definitions

* `Published2.GraphMap.subdivision f`: the subdivided graph, whose oriented edges are the strands
  of `f`.
-/

namespace Published2.GraphMap

variable {V L W K : Type*} {Γ : LinkGraph V L} {Δ : LinkGraph W K} (f : GraphMap Γ Δ)

/-- The vertices of the subdivided graph: those of `Γ`, and the points at which its edges are cut.
Such a point is the start of a strand `s` that is not the first one of its edge; if the edge has `n`
strands, the strand number `n - s.index` of the reversed edge starts at the same point. -/
abbrev SubdivisionVertex : Type _ :=
  V ⊕ Quot fun s t : {s : f.Strand // 0 < s.index} =>
    t.1.edge = Γ.reverse s.1.edge ∧ t.1.index = (f.onEdge s.1.edge).length - s.1.index

/-- The subdivision of `Γ` along the map `f`: every edge is cut into as many pieces as the edge path
over which `f` runs along it has edges, so that `f` takes the pieces to edges.  The oriented edges
are the strands; the reverse of a strand is the same piece in the other direction.

See more: standard textbooks
Convention: an edge that `f` takes to a vertex has no pieces and is left out, its ends being kept. -/
def subdivision : LinkGraph f.SubdivisionVertex f.Strand where
  reverse s := ⟨Γ.reverse s.edge, (f.onEdge s.edge).length - 1 - s.index, by
    have := s.index_lt
    rw [f.length_onEdge_reverse]
    omega⟩
  reverse_reverse s := Strand.ext (Γ.reverse_reverse _) (by
    have := s.index_lt
    have := f.length_onEdge_reverse s.edge
    dsimp only
    omega)
  reverse_ne s h := Γ.reverse_ne _ (congrArg Strand.edge h)
  target s :=
    if h : s.index + 1 < (f.onEdge s.edge).length then
      .inr (Quot.mk _ ⟨⟨s.edge, s.index + 1, h⟩, Nat.succ_pos _⟩)
    else .inl (Γ.target s.edge)

end Published2.GraphMap
