/-
Edges inverted by a group action, and the subdivision of edges.
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Group.Action.Defs

/-!
# Inverted edges

A group that acts on a graph may exchange the two ends of an edge.  Many statements on groups that
act on trees assume that this does not happen.  One reaches this by putting a new vertex in the
middle of every edge, or only in the middle of those that are inverted.

## Main definitions

* `Published3.IsInvertedEdge Γ G e`: the edge `e` of the graph `Γ` is inverted by the group `G`.
* `Published3.subdivideEdges Γ S`: the graph `Γ` with a new vertex in the middle of every edge in
  the set `S`.
-/

namespace Published3

variable {V : Type*} (Γ : SimpleGraph V) (G : Type*) [Group G] [MulAction G V]

/-- The edge `e` of the graph `Γ` is **inverted** by the action of the group `G`: some element of
`G` exchanges the two ends of `e`.  The group acts without inversions when no edge is inverted.

See more: standard notion (Bays, Geometrische Gruppentheorie I (CC BY-SA 4.0), Definition 2.6, Definition 2.10,
Remark 2.12; Morgan, Λ-trees and their applications, arXiv:math/9201265).
Convention: the action is given on the vertices and is meant to preserve the graph. -/
def IsInvertedEdge (e : Sym2 V) : Prop :=
  e ∈ Γ.edgeSet ∧ ∃ (g : G) (v w : V), e = s(v, w) ∧ g • v = w ∧ g • w = v

/-- The graph `Γ` with the edges in the set `S` **subdivided**: its vertices are those of `Γ` and
a new one for each edge in `S`, its midpoint, which is joined to the two ends of that edge in place
of the edge itself.  The other edges of `Γ` stay.  When `S` is the set of all edges, this is the
barycentric subdivision of `Γ`.

Original citation: Serre, Trees.
See more: standard notion (Wikipedia, Homeomorphism (graph theory); Friedl, Algebraic topology I-VI, Lemma
56.8).
Convention: Serre subdivides all edges, which is the case `S = Set.univ`. -/
def subdivideEdges (S : Set Γ.edgeSet) : SimpleGraph (V ⊕ S) where
  Adj
    | .inl v, .inl w => ∃ h : Γ.Adj v w, ⟨s(v, w), h⟩ ∉ S
    | .inl v, .inr e => v ∈ e.1.1
    | .inr e, .inl v => v ∈ e.1.1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (v | e) (w | f) h
    · exact ⟨h.1.symm, fun h' => h.2 (by simpa only [Sym2.eq_swap] using h')⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (v | e) h
    · exact h.1.ne rfl
    · exact h⟩

end Published3
