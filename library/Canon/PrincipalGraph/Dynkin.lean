import Canon.PrincipalGraph.Pointed
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Simply-laced Dynkin diagrams as pointed graphs

The principal graph of a subfactor of index below `4` is a Dynkin diagram of type `A`, `D` or `E`,
and in index `4` it is an extended or an infinite one. This file gives these diagrams as pointed
graphs, the relation of being isomorphic after the base vertex is forgotten, and connectedness of
a graph given by edge counts.

The trees with at most one vertex of degree three are built from the lengths of their three arms
(`PointedGraph.threeArmTree`). Each finite diagram is pointed at the end of a longest arm, and
each extended or infinite one at an extremal vertex, or at `0` when it has none.

## Main definitions

* `PointedGraph.UnderlyingIsomorphic`: isomorphism of the underlying graphs.
* `PointedGraph.IsConnected`: connectedness of the underlying graph.
* `PointedGraph.dynkinTypeA`, `dynkinTypeD`, `dynkinTypeE`: the Dynkin diagrams.
* `PointedGraph.affineDynkinA`, `affineDynkinD`, `affineDynkinE6`, `affineDynkinE7`,
  `affineDynkinE8`: the extended Dynkin diagrams.
* `PointedGraph.dynkinAInfty`, `dynkinAInftyInfty`, `dynkinDInfty`: the infinite Dynkin diagrams.
-/

universe u v

namespace PointedGraph

variable {V : Type u} {W : Type v}

/-- The underlying graphs of two pointed graphs are isomorphic: some bijection between the vertex
types keeps the number of edges between any two vertices. The base vertices play no role.

See more: standard textbooks -/
def UnderlyingIsomorphic (G : PointedGraph V) (H : PointedGraph W) : Prop :=
  ∃ e : V ≃ W, ∀ v w, H.adj (e v) (e w) = G.adj v w

/-- The graph is connected: any two vertices are joined by a chain of edges.

See more: standard textbooks -/
def IsConnected (G : PointedGraph V) : Prop :=
  (SimpleGraph.fromRel fun v w => G.adj v w ≠ 0).Connected

/-- The tree on the vertices `0, …, p + q + r` with three arms of `p`, `q` and `r` edges at the
vertex `p`: the path `0 - 1 - ⋯ - (p + q)`, and a path of `r` edges from `p` through the vertices
`p + q + 1, …, p + q + r`. It is pointed at `0`, the end of the arm of `p` edges. -/
def threeArmTree (p q r : ℕ) : PointedGraph (Fin (p + q + r + 1)) :=
  ofSimpleGraph (SimpleGraph.fromRel fun i j : Fin (p + q + r + 1) =>
    (i.val + 1 = j.val ∧ (j.val ≤ p + q ∨ p + q + 1 ≤ i.val)) ∨
      (i.val = p ∧ j.val = p + q + 1)) 0

/-- The Dynkin diagram `Aₙ`: the path with `n` vertices, pointed at an end.

See more: jones-morrison-snyder-index-5 p.18
Convention: meant for `n ≥ 1`; at `n = 0` it is read as `A₁`, one vertex. -/
def dynkinTypeA (n : ℕ) : PointedGraph (Fin (n - 1 + 1)) :=
  ofSimpleGraph (SimpleGraph.fromRel fun i j : Fin (n - 1 + 1) => i.val + 1 = j.val) 0

/-- The Dynkin diagram `Dₙ`: the tree with three arms of `n - 3`, `1` and `1` edges at one vertex,
that is the path with `n - 1` vertices and one further vertex joined to the second vertex from
one end. It is pointed at the end of the arm of `n - 3` edges.

See more: jones-morrison-snyder-index-5 p.18
Convention: meant for `n ≥ 4`; for `n ≤ 3` it is the path with three vertices pointed at the middle. -/
def dynkinTypeD (n : ℕ) : PointedGraph (Fin (n - 3 + 1 + 1 + 1)) :=
  threeArmTree (n - 3) 1 1

/-- The Dynkin diagram `Eₙ` for `n = 6, 7, 8`: the tree with three arms of `n - 4`, `2` and `1`
edges at one vertex, pointed at the end of the arm of `n - 4` edges, a longest one.

See more: jones-morrison-snyder-index-5 p.18
Convention: meant for `n = 6, 7, 8`; for other `n` it is the tree with arms of `n - 4`, `2` and `1` edges. -/
def dynkinTypeE (n : ℕ) : PointedGraph (Fin (n - 4 + 2 + 1 + 1)) :=
  threeArmTree (n - 4) 2 1

/-- The extended Dynkin diagram of type `A` with index `n`: the cycle on `n + 1` vertices, which
for `n = 1` is two vertices joined by a double edge. It is pointed at `0`.

See more: jones-morrison-snyder-index-5 p.19
Convention: meant for `n ≥ 1`; at `n = 0` the loop at the vertex is counted twice. -/
def affineDynkinA (n : ℕ) : PointedGraph (Fin (n + 1)) where
  adj v w := (if w = v + 1 then 1 else 0) + (if v = w + 1 then 1 else 0)
  adj_comm _ _ := Nat.add_comm _ _
  base := 0

/-- The extended Dynkin diagram of type `D` with index `n`: `n + 1` vertices, the path
`0 - 1 - ⋯ - (n - 2)` with one further vertex `n - 1` at `n - 3` and one further vertex `n` at
`1`. For `n = 4` it is the star with four edges. It is pointed at the end `0`.

See more: jones-morrison-snyder-index-5 p.19
Convention: meant for `n ≥ 4`, where it is a tree on `n + 1` vertices; for smaller `n` the same rule for the edges is applied. -/
def affineDynkinD (n : ℕ) : PointedGraph (Fin (n + 1)) :=
  ofSimpleGraph (SimpleGraph.fromRel fun i j : Fin (n + 1) =>
    (i.val + 1 = j.val ∧ j.val + 1 < n) ∨ (i.val + 3 = n ∧ j.val + 1 = n) ∨
      (i.val = 1 ∧ j.val = n)) 0

/-- The extended Dynkin diagram of `E₆`: the tree with three arms of two edges each at one
vertex, pointed at an end.

See more: jones-morrison-snyder-index-5 p.19 -/
def affineDynkinE6 : PointedGraph (Fin 7) :=
  threeArmTree 2 2 2

/-- The extended Dynkin diagram of `E₇`: the tree with three arms of three, three and one edges
at one vertex, pointed at the end of an arm of three edges.

See more: jones-morrison-snyder-index-5 p.19 -/
def affineDynkinE7 : PointedGraph (Fin 8) :=
  threeArmTree 3 3 1

/-- The extended Dynkin diagram of `E₈`: the tree with three arms of five, two and one edges at
one vertex, pointed at the end of the arm of five edges.

See more: jones-morrison-snyder-index-5 p.19 -/
def affineDynkinE8 : PointedGraph (Fin 9) :=
  threeArmTree 5 2 1

/-- The infinite Dynkin diagram of type `A`: the one-sided infinite path, pointed at its end.

See more: jones-morrison-snyder-index-5 p.19 -/
def dynkinAInfty : PointedGraph ℕ :=
  ofSimpleGraph (SimpleGraph.fromRel fun i j : ℕ => i + 1 = j) 0

/-- The two-sided infinite path, pointed at `0`.

See more: standard textbooks -/
def dynkinAInftyInfty : PointedGraph ℤ :=
  ofSimpleGraph (SimpleGraph.fromRel fun i j : ℤ => i + 1 = j) 0

/-- The infinite Dynkin diagram of type `D`: the one-sided infinite path `1 - 2 - 3 - ⋯` with one
further vertex `0` joined to the second vertex `2`, pointed at `0`.

See more: jones-morrison-snyder-index-5 p.19 -/
def dynkinDInfty : PointedGraph ℕ :=
  ofSimpleGraph (SimpleGraph.fromRel fun i j : ℕ => (i = 0 ∧ j = 2) ∨ (1 ≤ i ∧ i + 1 = j)) 0

end PointedGraph
