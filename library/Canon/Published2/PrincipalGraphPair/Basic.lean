import Canon.Lemmas.Links2.PointedGraph.Levels
import Canon.Published2.Paragroup.FourGraphs

/-!
# Pairs of principal graphs with dual data

A subfactor `N ⊆ M` has a principal graph and a dual principal graph. Their vertices stand for
irreducible bimodules: at even depths for `N`-`N` and `M`-`M` bimodules, at odd depths for `N`-`M`
and `M`-`N` bimodules. The dual of an `N`-`M` bimodule is an `M`-`N` bimodule, so taking duals keeps
the even vertices in their graph and exchanges the odd vertices of the two graphs. Two copies of
both graphs fit around a square, Ocneanu's 4-partite graph.

## Main definitions

* `Published2.PrincipalGraphPair`: two pointed bipartite graphs with the duality of their vertices.
* `Published2.PrincipalGraphPair.swap`: the pair with its graphs exchanged.
* `Published2.PrincipalGraphPair.fourGraphs`: the 4-partite graph.
* `Published2.PrincipalGraphPair.IsAssociative`: equally many paths either way around the square.
-/

namespace Published2

open Published2.PointedGraph

/-- A pair of principal graphs with dual data. It consists of two connected pointed graphs without
edges between vertices of equal depth, and of an involution on their vertices, called duality. A
vertex and its dual have the same depth; they lie in the same graph when the depth is even and in
different graphs when it is odd.

See more: amp-classification-subfactors-index p.7
See more: amp-classification-subfactors-index p.8
See more: jones-morrison-snyder-index-5 p.7
Convention: every such pair of graphs is meant, whether or not it comes from a subfactor. -/
structure PrincipalGraphPair (V W : Type) where
  /-- The principal graph. -/
  principal : PointedGraph V
  /-- The dual principal graph. -/
  dualPrincipal : PointedGraph W
  /-- The principal graph is connected. -/
  isConnected_principal : principal.IsConnected
  /-- The dual principal graph is connected. -/
  isConnected_dualPrincipal : dualPrincipal.IsConnected
  /-- The principal graph is bipartite. -/
  depth_ne_principal : ∀ v v', principal.adj v v' ≠ 0 → depth principal v ≠ depth principal v'
  /-- The dual principal graph is bipartite. -/
  depth_ne_dualPrincipal : ∀ w w', dualPrincipal.adj w w' ≠ 0 →
    depth dualPrincipal w ≠ depth dualPrincipal w'
  /-- The dual of a vertex. -/
  dual : V ⊕ W → V ⊕ W
  /-- The dual of the dual of a vertex is the vertex. -/
  dual_dual : ∀ x, dual (dual x) = x
  /-- Duality keeps depths. -/
  depth_dual : ∀ x, Sum.elim (depth principal) (depth dualPrincipal) (dual x) =
    Sum.elim (depth principal) (depth dualPrincipal) x
  /-- The dual of a vertex of the principal graph lies in it exactly when the vertex is even. -/
  isLeft_dual_inl : ∀ v, (dual (.inl v)).isLeft ↔ v ∈ evenVertices principal
  /-- The same for a vertex of the dual principal graph. -/
  isRight_dual_inr : ∀ w, (dual (.inr w)).isRight ↔ w ∈ evenVertices dualPrincipal

namespace PrincipalGraphPair

variable {V W : Type} (P : PrincipalGraphPair V W)

/-- The pair for the dual subfactor: the two graphs are exchanged.

See more: jones-morrison-snyder-index-5 p.7 -/
def swap : PrincipalGraphPair W V where
  principal := P.dualPrincipal
  dualPrincipal := P.principal
  isConnected_principal := P.isConnected_dualPrincipal
  isConnected_dualPrincipal := P.isConnected_principal
  depth_ne_principal := P.depth_ne_dualPrincipal
  depth_ne_dualPrincipal := P.depth_ne_principal
  dual x := (P.dual x.swap).swap
  dual_dual x := by simp [P.dual_dual]
  depth_dual x := by
    have := P.depth_dual x.swap
    cases x <;> cases h : P.dual _ <;> simp_all
  isLeft_dual_inl w := by simpa using P.isRight_dual_inr w
  isRight_dual_inr v := by simpa using P.isLeft_dual_inl v

/-- The number of edges between two vertices of the two graphs, seen as one graph with two
components. -/
def adj : V ⊕ W → V ⊕ W → ℕ
  | .inl v, .inl v' => P.principal.adj v v'
  | .inr w, .inr w' => P.dualPrincipal.adj w w'
  | _, _ => 0

open Classical in
/-- Ocneanu's 4-partite graph of the pair, with given positive weights. The upper graph is the
principal graph, from its even vertices to its odd ones; the lower graph is the dual principal
graph, from its odd vertices to its even ones. A vertex of the upper graph and a vertex of the lower
graph are joined by as many vertical edges as there are edges between their duals.

See more: amp-classification-subfactors-index p.10
See more: jones-morrison-snyder-index-5 p.10 -/
noncomputable def fourGraphs (d : V ⊕ W → ℝ) (hd : ∀ x, 0 < d x) : Paragroup.FourGraphs V W where
  upper :=
    { adj := P.principal.adj
      adj_comm := P.principal.adj_comm
      side := fun v => decide (v ∈ oddVertices P.principal)
      side_ne := fun v v' h => by
        have h1 := mem_evenVertices_iff_mem_oddVertices P.isConnected_principal h
          (P.depth_ne_principal v v' h)
        have h2 := mem_oddVertices_iff_notMem (depth_ne_top P.isConnected_principal v)
        simp only [ne_eq, decide_eq_decide]
        tauto }
  lower :=
    { adj := P.dualPrincipal.adj
      adj_comm := P.dualPrincipal.adj_comm
      side := fun w => decide (w ∈ evenVertices P.dualPrincipal)
      side_ne := fun w w' h => by
        have h1 := mem_evenVertices_iff_mem_oddVertices P.isConnected_dualPrincipal h
          (P.depth_ne_dualPrincipal w w' h)
        have h2 := mem_oddVertices_iff_notMem (depth_ne_top P.isConnected_dualPrincipal w')
        simp only [ne_eq, decide_eq_decide]
        tauto }
  Edge v w := Fin (P.adj (P.dual (.inl v)) (P.dual (.inr w)))
  side_eq v w e := by
    have h1 := P.isLeft_dual_inl v
    have h2 := P.isRight_dual_inr w
    have h3 := mem_oddVertices_iff_notMem (depth_ne_top P.isConnected_principal v)
    have h4 := e.pos
    simp only [decide_eq_decide]
    revert h1 h2 h4
    cases P.dual (.inl v) <;> cases P.dual (.inr w) <;> simp [adj] <;> tauto
  upperWeight v := d (.inl v)
  lowerWeight w := d (.inr w)
  upperWeight_pos v := hd _
  lowerWeight_pos w := hd _

/-- The associativity constraint: between any two vertices there are as many paths that first follow
an edge and then an edge of the dual vertices as paths that do so in the other order. These are the
two ways around the 4-partite graph between opposite corners.

See more: amp-classification-subfactors-index p.11 -/
def IsAssociative : Prop :=
  ∀ x y, Nonempty ((Σ z, Fin (P.adj x z) × Fin (P.adj (P.dual z) (P.dual y))) ≃
    Σ z, Fin (P.adj (P.dual x) (P.dual z)) × Fin (P.adj z y))

end PrincipalGraphPair

end Published2
