/-
Subdividing an edge of a multigraph.
-/
import Mathlib.Combinatorics.Graph.Basic

/-!
# Subdividing an edge

To subdivide an edge of a graph, put a new vertex on it. The edge becomes a path of two edges, one
of which keeps the name of the edge.

## Main definition

* `Published3.subdivideEdge h`: the graph with the edge of the link `h` subdivided.
-/

namespace Published3

open scoped Graph

variable {α β : Type*} {G : Graph α β} {e : β} {x y : α}

/-- The multigraph `G` with the edge `e` from `x` to `y` **subdivided** by one new vertex `none`:
the edge `e` now runs from `x` to the new vertex, and an added edge `none` joins `y` and the new
vertex. The other vertices and edges are those of `G`. When `e` is a loop, the two edges are
parallel.

See more: standard notion (Wikipedia, Homeomorphism (graph theory); Schluchter, Cosets, voltages, and derived
embeddings, arXiv:1411.4358; Friedl, Algebraic topology I-VI)
Convention: the edge `e` keeps its end `x`, the added edge has the end `y`; to exchange the roles of `x` and `y` gives an isomorphic graph. -/
def subdivideEdge (h : G.IsLink e x y) : Graph (Option α) (Option β) where
  vertexSet := insert none (some '' V(G))
  edgeSet := insert none (some '' E(G))
  IsLink
    | none, v, w => s(v, w) = s(some y, none)
    | some f, v, w => f = e ∧ s(v, w) = s(some x, none) ∨
        f ≠ e ∧ ∃ a b, G.IsLink f a b ∧ v = some a ∧ w = some b
  isLink_symm
    | none, _ => ⟨fun _ _ h => Sym2.eq_swap.trans h⟩
    | some f, _ => ⟨fun v w h => h.imp (fun h => ⟨h.1, Sym2.eq_swap.trans h.2⟩)
        fun ⟨hf, a, b, h, ha, hb⟩ => ⟨hf, b, a, h.symm, hb, ha⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    have key : ∀ {p q v w v' w' : Option α}, s(v, w) = s(p, q) → s(v', w') = s(p, q) →
        v = v' ∨ v = w' := fun h h' => by
      rcases Sym2.eq_iff.1 (h.trans h'.symm) with h | h
      exacts [.inl h.1, .inr h.1]
    rintro (_ | f) v w v' w' h h'
    · exact key h h'
    · rcases h with ⟨hf, h⟩ | ⟨hf, a, b, h, rfl, rfl⟩ <;>
        rcases h' with ⟨hf', h'⟩ | ⟨hf', a', b', h', rfl, rfl⟩
      · exact key h h'
      · exact (hf' hf).elim
      · exact (hf hf').elim
      · exact (h.left_eq_or_eq h').imp (congrArg some) (congrArg some)
  edge_mem_iff_exists_isLink := by
    rintro (_ | f)
    · exact ⟨fun _ => ⟨some y, none, rfl⟩, fun _ => .inl rfl⟩
    · by_cases hf : f = e
      · subst hf
        exact ⟨fun _ => ⟨some x, none, .inl ⟨rfl, rfl⟩⟩, fun _ => .inr ⟨f, h.edge_mem, rfl⟩⟩
      · simp [hf, Graph.edge_mem_iff_exists_isLink]
  left_mem_of_isLink := by
    have key : ∀ {p v w : Option α}, s(v, w) = s(p, none) → p ∈ insert none (some '' V(G)) →
        v ∈ insert none (some '' V(G)) := fun h hp => by
      rcases Sym2.eq_iff.1 h with h | h
      · exact h.1 ▸ hp
      · exact .inl h.1
    rintro (_ | f) v w hl
    · exact key hl (.inr ⟨y, h.right_mem, rfl⟩)
    · rcases hl with ⟨-, hl⟩ | ⟨-, a, b, hl, rfl, -⟩
      · exact key hl (.inr ⟨x, h.left_mem, rfl⟩)
      · exact .inr ⟨a, hl.left_mem, rfl⟩

end Published3
