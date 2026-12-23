import Canon.Published2.PointedGraph.Depth

/-!
# Stability of a pointed graph at a depth

A principal graph is stable at a depth from which the edges lead on one by one: the next level has
no branch points, no vertices with two edges back and no multiple edges.

## Main definition

* `Published2.PointedGraph.IsStableAt G n`: the pointed graph `G` is stable at depth `n`.
-/

namespace Published2.PointedGraph

universe u

variable {V : Type u}

/-- The pointed graph `G` is **stable at depth `n`** if it does not split, does not merge and has no
multiple edge between the depths `n` and `n + 1`.

See more: amp-classification-subfactors-index p.12
See more: jones-morrison-snyder-index-5 p.32 -/
structure IsStableAt (G : PointedGraph V) (n : ℕ) : Prop where
  /-- The graph does not split: two edges from a vertex of depth `n` to depth `n + 1` end in the
  same vertex. -/
  not_split : ∀ v w w', depth G v = n → depth G w = n + 1 → depth G w' = n + 1 →
    G.adj v w ≠ 0 → G.adj v w' ≠ 0 → w = w'
  /-- The graph does not merge: two edges from depth `n` to a vertex of depth `n + 1` begin in the
  same vertex. -/
  not_merge : ∀ v v' w, depth G v = n → depth G v' = n → depth G w = n + 1 →
    G.adj v w ≠ 0 → G.adj v' w ≠ 0 → v = v'
  /-- At most one edge joins a vertex of depth `n` and a vertex of depth `n + 1`. -/
  adj_le_one : ∀ v w, depth G v = n → depth G w = n + 1 → G.adj v w ≤ 1

end Published2.PointedGraph
