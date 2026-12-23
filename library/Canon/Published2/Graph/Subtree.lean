import Canon.Published2.FatGraphMoves.Subgraph
import Canon.Published2.Graph.Action
import Mathlib.Data.Set.Finite.Basic
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Cocompact subtrees

## Main definition

* `Published2.Graph.IsCocompactSubtree G Γ S`: the edges `S` form a subtree of the tree `Γ` on which
  the group `G` acts cocompactly.
-/

namespace Published2.Graph

variable {V L : Type*} (G : Type*) [Group G] [MulAction G V] [MulAction G L]

/-- Let the group `G` act on the tree `Γ`.  The set `S` of oriented edges is a **cocompact subtree**
if it is a connected subgraph with at least one edge, `G` carries it into itself, and its edges lie
in finitely many orbits, so that its quotient by `G` is a finite graph.

See more: standard notion (J. R. Stallings, Topology of finite graphs, Invent. Math. 71 (1983))
Convention: a subtree is given by its oriented edges, so a single vertex without edges is left out. -/
structure IsCocompactSubtree (Γ : LinkGraph V L) (S : Set L) : Prop
    extends IsTree Γ, IsAction G Γ where
  nonempty_edges : S.Nonempty
  isSubgraph : FatGraphMoves.IsSubgraph Γ S
  exists_path : ∀ e ∈ S, ∀ f ∈ S, ∃ p, IsEdgePath Γ (Γ.target e) p (Γ.target f) ∧ ∀ k ∈ p, k ∈ S
  smul_mem (g : G) : ∀ e ∈ S, g • e ∈ S
  finite : ((Quotient.mk'' : L → MulAction.orbitRel.Quotient G L) '' S).Finite

end Published2.Graph
