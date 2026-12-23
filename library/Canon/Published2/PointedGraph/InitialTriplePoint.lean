import Canon.Published2.PointedGraph.Depth

/-!
# Initial triple points

The principal graph of a subfactor starts as a path from its distinguished vertex. Often it first
branches at a vertex with three edges, from which two single edges lead on. Triple point
obstructions restrict how such a graph goes on.

## Main definition

* `Published2.PointedGraph.HasInitialTriplePoint G n`: the pointed graph `G` has an initial triple
  point at depth `n`.
-/

namespace Published2.PointedGraph

universe u

variable {V : Type u}

/-- The pointed graph `G` has an **initial triple point** at depth `n`, where `n ≥ 1`: it begins
like the graph

`0 — 1 — ⋯ — n`,

with two more vertices joined to the vertex `n`, where the numbers are depths. In detail, there is
one vertex of each depth up to `n`, there are two vertices of depth `n + 1`, and no vertex of depth
at most `n` lies on a loop or on a multiple edge. Then the vertex of depth `n` has three edges, one
back to the vertex of depth `n - 1` and one to each of the two vertices of depth `n + 1`.

See more: amp-classification-subfactors-index p.56
See more: amp-classification-subfactors-index p.44
See more: jones-morrison-snyder-index-5 p.31 -/
def HasInitialTriplePoint (G : PointedGraph V) (n : ℕ) : Prop :=
  0 < n ∧ (∀ k : ℕ, k ≤ n → ∃! v, depth G v = k) ∧ {v | depth G v = n + 1}.ncard = 2 ∧
    ∀ v, depth G v ≤ n → G.adj v v = 0 ∧ ∀ w, G.adj v w ≤ 1

end Published2.PointedGraph
