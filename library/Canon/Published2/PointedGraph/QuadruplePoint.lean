import Canon.Published2.PointedGraph.Depth

/-!
# Quadruple points with two univalent neighbours

Some principal graphs branch first at a vertex with four edges, and two of the three edges that lead
on from there end at once, so that only one arm can grow.  The graph 3311 is an example.

## Main definition

* `Published2.PointedGraph.HasUnivalentQuadruplePoint G n`: the pointed graph `G` branches in this
  way at depth `n`.
-/

namespace Published2.PointedGraph

universe u

variable {V : Type u}

/-- The pointed graph `G` branches first at depth `n`, where `n ≥ 1`, and its branch point is a
**quadruple point with two univalent vertices adjacent to it**.  So `G` begins like the graph

`0 — 1 — ⋯ — n`,

with three more vertices joined to the vertex `n`, where the numbers are depths, and two of the
three have no other edge.  In detail, there is one vertex of each depth up to `n`, no vertex of
depth at most `n` lies on a loop or on a multiple edge, there are three vertices of depth `n + 1`,
and at least two of them are joined to the vertex of depth `n` only.

See more: jones-morrison-snyder-index-5 p.33 -/
def HasUnivalentQuadruplePoint (G : PointedGraph V) (n : ℕ) : Prop :=
  0 < n ∧ (∀ k : ℕ, k ≤ n → ∃! v, depth G v = k) ∧
    (∀ v, depth G v ≤ n → G.adj v v = 0 ∧ ∀ w, G.adj v w ≤ 1) ∧
    {v | depth G v = n + 1}.ncard = 3 ∧
    2 ≤ {v | depth G v = n + 1 ∧ ∀ w, G.adj v w ≠ 0 → depth G w = n}.ncard

end Published2.PointedGraph
