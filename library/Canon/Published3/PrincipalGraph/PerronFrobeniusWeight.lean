import Canon.PrincipalGraph.Pointed
import Mathlib.Data.Real.Basic

/-!
# The Perron–Frobenius weights of a pointed graph

The vertices of the principal graph of a subfactor carry weights, the dimensions of the bimodules
that they stand for. They are the entries of the positive eigenvector of the adjacency matrix that
is `1` at the base vertex.

## Main definition

* `Published3.IsPerronFrobeniusWeight G β μ`: `μ` is this eigenvector, with eigenvalue `β`.
-/

namespace Published3

variable {V : Type*} [Fintype V]

/-- The numbers `μ v` are the **Perron–Frobenius weights** of the vertices `v` of the finite pointed
graph `G`, with eigenvalue `β`: the base vertex has weight `1`, all weights are positive, and the
weights of the neighbours of a vertex `v`, counted with the number of edges, add up to `β * μ v`.
For a connected graph exactly one `β` and one `μ` have these properties.

See more: asaeda-haagerup-exotic-subfactors p.28
See more: asaeda-haagerup-exotic-subfactors p.42 -/
def IsPerronFrobeniusWeight (G : PointedGraph V) (β : ℝ) (μ : V → ℝ) : Prop :=
  μ G.base = 1 ∧ (∀ v, 0 < μ v) ∧ ∀ v, ∑ w, (G.adj v w : ℝ) * μ w = β * μ v

end Published3
