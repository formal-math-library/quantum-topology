/-
The quivers of a once-punctured annulus and of a pair of pants.
-/
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Fintype.Sum
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# The quivers of a once-punctured annulus and of a pair of pants

The cluster algebras of triangulated surfaces whose number of seeds grows quadratically or cubically
belong to the once-punctured annulus and to the pair of pants.  Fomin, Shapiro and Thurston draw a
quiver for each of them as a diagram `Γ(n₁, n₂)` or `Γ(n₁, n₂, n₃)`, where `n₁, n₂, n₃` are the
numbers of marked points on the boundary circles, and orient the edges of its triangles.

A diagram consists of paths, whose ends may be joined as follows: the two end vertices form a double
edge, and each of them is joined to the neighbour of the other.

## Main definitions

* `Published3.Cluster.puncturedAnnulusDiagram n₁ n₂`: the diagram `Γ(n₁, n₂)`.
* `Published3.Cluster.pantsDiagram n₁ n₂ n₃`: the diagram `Γ(n₁, n₂, n₃)`.
* `Published3.Cluster.IsQuiverOfDiagram D B`: the quiver with the matrix `B` is an orientation of
  the diagram `D` in which all triangles are oriented cycles.
-/

namespace Published3.Cluster

/-- The number of edges between the vertices with the numbers `i` and `j` of a path. -/
def pathEdges (i j : ℕ) : ℕ :=
  if i + 1 = j ∨ j + 1 = i then 1 else 0

/-- The number of edges between the vertices with the numbers `i` and `j` of two paths, counted from
the ends at which they are joined: the ends `0` and `0` form a double edge, and `0` is joined to `1`
in both ways. -/
def endEdges (i j : ℕ) : ℕ :=
  2 - (i + j)

/-- The diagram `Γ(n₁, n₂)` of the once-punctured annulus with `n₁` and `n₂` marked points on its
boundary circles, as the number of edges between two vertices.

It consists of a path with `n₁` vertices, a path with `n₂ + 2` vertices joined to it at their ends
with the number `0`, and a further vertex, joined to the last but one vertex of the second path.  In
the source the first path is `a_{n₁}, …, a₁`, the second is `b_{n₂ + 1}, …, b₀`, and the further
vertex is `b₀'`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.44
Convention: the vertices of the paths are numbered from the double edge outwards, from `0`; in the source `n₁` and `n₂` are positive. -/
def puncturedAnnulusDiagram (n₁ n₂ : ℕ) :
    Fin n₁ ⊕ Fin (n₂ + 2) ⊕ Unit → Fin n₁ ⊕ Fin (n₂ + 2) ⊕ Unit → ℕ
  | .inl i, .inl j => pathEdges i j
  | .inl i, .inr (.inl j) | .inr (.inl j), .inl i => endEdges i j
  | .inr (.inl i), .inr (.inl j) => pathEdges i j
  | .inr (.inl i), .inr (.inr _) | .inr (.inr _), .inr (.inl i) => if (i : ℕ) = n₂ then 1 else 0
  | _, _ => 0

/-- The diagram `Γ(n₁, n₂, n₃)` of the pair of pants with `n₁`, `n₂` and `n₃` marked points on its
boundary circles, as the number of edges between two vertices.

It consists of three paths with `n₁`, `n₂ + 3` and `n₃` vertices, the first and the last of them
being joined to the two ends of the middle one.  In the source they are `a_{n₁}, …, a₁`, then
`b_{n₂ + 2}, …, b₀`, and `c_{n₃}, …, c₁`.

See more: fomin-shapiro-thurston-triangulated-surfaces p.44
Convention: the vertices of each path are numbered from `0` in the order given; in the source `n₁`, `n₂` and `n₃` are positive. -/
def pantsDiagram (n₁ n₂ n₃ : ℕ) :
    Fin n₁ ⊕ Fin (n₂ + 3) ⊕ Fin n₃ → Fin n₁ ⊕ Fin (n₂ + 3) ⊕ Fin n₃ → ℕ
  | .inl i, .inl j => pathEdges i j
  | .inl i, .inr (.inl j) | .inr (.inl j), .inl i => endEdges i j
  | .inr (.inl i), .inr (.inl j) => pathEdges i j
  | .inr (.inl i), .inr (.inr j) | .inr (.inr j), .inr (.inl i) => endEdges i.rev j
  | .inr (.inr i), .inr (.inr j) => pathEdges i j
  | _, _ => 0

/-- The quiver with the matrix `B` is a *quiver of the diagram* `D`: after a relabelling `e` of its
vertices it is an orientation of `D` in which every triangle is an oriented cycle. So `B` is
skew-symmetric, `|B i j|` is the number of edges of `D` between `e i` and `e j`, and in a triangle
`i, j, k` the arrows are either `i → j → k` or `k → j → i`. The edges outside triangles are oriented
arbitrarily.

See more: fomin-shapiro-thurston-triangulated-surfaces p.44 -/
def IsQuiverOfDiagram {V W : Type*} (D : W → W → ℕ) (B : Matrix V V ℤ) : Prop :=
  ∃ e : V ≃ W, (∀ i j, B j i = -B i j ∧ |B i j| = D (e i) (e j)) ∧
    ∀ i j k, B i j * B j k * B k i ≠ 0 → 0 < B i j * B j k

end Published3.Cluster
