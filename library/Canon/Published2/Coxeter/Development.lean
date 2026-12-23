import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.GroupTheory.Coset.Basic

/-!
# The development of a graph of subgroups

Let `T` be a graph, for instance a tree, with a subgroup `P_v` of a group `G` at every vertex `v`;
the subgroup of an edge is the intersection of those of its ends.  The development is the graph on
which `G` acts with a copy of `T` as fundamental domain and with the groups `P_v` as stabilisers of
its vertices: its vertices are the left cosets `g P_v`, and `g P_u` and `g P_v` are joined when `u`
and `v` are.

## Main definitions

* `Published2.Coxeter.DevelopmentVertex P`: the vertices of the development.
* `Published2.Coxeter.development T P`: the development.
-/

namespace Published2.Coxeter

variable {V G : Type*} [Group G]

/-- The **vertices of the development** of a graph of subgroups `P_v` of a group `G`: the disjoint
union, over the vertices `v` of the graph, of the sets `G / P_v` of left cosets.

See more: standard textbooks -/
def DevelopmentVertex (P : V → Subgroup G) : Type _ := (v : V) × G ⧸ P v

/-- The **development** of a graph `T` of subgroups `P_v` of a group `G`: the graph whose vertices
are the left cosets `g P_v`, one set `G / P_v` for every vertex `v` of `T`, and in which the cosets
`g P_u` and `g P_v` of every element `g` are joined for all adjacent `u` and `v`.

See more: standard textbooks
Convention: the group of an edge of `T` is the intersection of the groups of its ends, so that the development has no multiple edges; `T` is any simple graph and `G` any group, such as a tree and a Coxeter group. -/
def development (T : SimpleGraph V) (P : V → Subgroup G) : SimpleGraph (DevelopmentVertex P) where
  Adj a b := T.Adj a.1 b.1 ∧ ∃ g : G, (g : G ⧸ P a.1) = a.2 ∧ (g : G ⧸ P b.1) = b.2
  symm := ⟨fun _ _ ⟨h, g, ha, hb⟩ => ⟨h.symm, g, hb, ha⟩⟩
  loopless := ⟨fun _ h => T.loopless.irrefl _ h.1⟩

end Published2.Coxeter
