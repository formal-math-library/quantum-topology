/-
Maximal trees of an oriented graph.
-/
import Canon.Combinatorics.Multigraph.TuttePolynomial

/-!
# Maximal trees

In Bass–Serre theory a graph is given by its vertices and by edges with a tail and a head.  This
file has the maximal trees of such a graph.

## Main definitions

* `Published3.BassSerre.orientedGraph tail head`: the graph as a multigraph.
* `Published3.BassSerre.IsMaximalTree tail head T`: the edges in `T` form a maximal tree.
-/

namespace Published3.BassSerre

variable {V E : Type*}

/-- The multigraph with the vertices `V` and the edges `E`, where the edge `e` joins `tail e` and
`head e`. -/
def orientedGraph (tail head : E → V) : Graph V E where
  vertexSet := Set.univ
  IsLink e x y := (tail e = x ∧ head e = y) ∨ (tail e = y ∧ head e = x)
  edgeSet := Set.univ
  isLink_symm _ _ := ⟨fun _ _ => Or.symm⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e := iff_of_true trivial ⟨tail e, head e, .inl ⟨rfl, rfl⟩⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- The edges in `T` form a **maximal tree** of the graph with the vertices `V` and the edges `E`
from `tail e` to `head e`: with all vertices and these edges it is a tree, a connected graph without
cycles.

Original citation: Serre, Trees.
See more: standard notion (Bays, Geometrische Gruppentheorie I, §2.4.1, Lemmas 2.22-2.23; Friedl, Algebraic
topology I-VI; Diekert and Weiß, Context-Free Groups and Bass-Serre Theory, arXiv:1307.8297)
Convention: for a connected graph, where the maximal trees are the trees that contain all vertices; the graph without vertices has none. -/
def IsMaximalTree (tail head : E → V) (T : Set E) : Prop :=
  ((orientedGraph tail head).restrict T).IsSpanningTree (orientedGraph tail head)

end Published3.BassSerre
