/-
The Perron–Frobenius vector of a finite connected pointed graph.
-/
import Canon.Lemmas.Links2.PrincipalGraph.PerronVector

/-!
# The Perron–Frobenius vector of a pointed graph

A finite connected graph has, up to a factor, exactly one eigenvector with positive entries.  When
the graph is the principal graph of a subfactor the vector is normalised at the distinguished
vertex, and its entries are the dimensions of the bimodules that the vertices stand for.

## Main definitions

* `Published2.PointedGraph.perronVector G hG`: the positive eigenvector of the finite connected
  pointed graph `G` with the entry `1` at the base vertex.
-/

namespace Published2.PointedGraph

variable {V : Type*} [Fintype V]

/-- The **Perron–Frobenius vector** of a finite connected pointed graph `G`: the one eigenvector of
the adjacency matrix of `G` whose entries are positive and whose entry at the base vertex is `1`.

See more: jones-morrison-snyder-index-5 p.34 -/
noncomputable def perronVector (G : PointedGraph V) (hG : G.IsConnected) : V → ℝ :=
  (PointedGraph.existsUnique_pos_eigenvector hG).choose

end Published2.PointedGraph
