import Mathlib.Data.Matrix.Mul

/-!
# Subadditive and superadditive functions on a graph

A positive function `x` on the vertices of a finite graph with adjacency matrix `B` is compared
with half the sum of its values over the neighbours of a vertex. By theorems of Vinberg and of
Happel, Preiser and Ringel, a connected graph with a function for which `B x < 2 x` at every vertex
is a Dynkin diagram, and a graph with a function for which `2 x ≤ B x` is none.

## Main definitions

* `Published3.IsStrictlySubadditive B x`: the positive function `x` satisfies `B x < 2 x` at every
  vertex.
* `Published3.IsSuperadditive B x`: the positive function `x` satisfies `2 x ≤ B x` at every vertex.
-/

namespace Published3

variable {V : Type*} [Fintype V]

/-- The function `x` on the vertices of the graph with the adjacency matrix `B` is strictly
subadditive: its values are positive integers, and at every vertex `v` the sum of `x` over the
neighbours of `v`, each counted as often as there are edges, is less than `2 x(v)`.

See more: standard textbooks -/
def IsStrictlySubadditive (B : Matrix V V ℕ) (x : V → ℕ) : Prop :=
  (∀ v, 0 < x v) ∧ ∀ v, (B.mulVec x) v < 2 * x v

/-- The function `x` on the vertices of the graph with the adjacency matrix `B` is superadditive:
its values are positive integers, and at every vertex `v` the sum of `x` over the neighbours of
`v`, each counted as often as there are edges, is at least `2 x(v)`.

See more: standard textbooks -/
def IsSuperadditive (B : Matrix V V ℕ) (x : V → ℕ) : Prop :=
  (∀ v, 0 < x v) ∧ ∀ v, 2 * x v ≤ (B.mulVec x) v

end Published3
