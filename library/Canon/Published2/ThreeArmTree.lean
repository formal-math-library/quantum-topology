/-
The trees with three arms.
-/
import Canon.PrincipalGraph.Dynkin

/-!
# The trees with three arms

Three chains of vertices that start at a common further vertex form a tree.  The Dynkin diagrams of
types `D` and `E` and the extended diagrams of `E₆`, `E₇` and `E₈` are of this kind.

## Main definition

* `Published2.ThreeArmTree.tree p q r`: the tree `T_{p,q,r}` on `p + q + r + 1` vertices.
-/

namespace Published2.ThreeArmTree

/-- The tree `T_{p,q,r}`: one vertex with three arms, which have `p`, `q` and `r` further vertices.
It consists of three chains with `p`, `q` and `r` vertices and of one more vertex that is joined to
one end of each chain.

See more: fomin-zelevinsky-cluster-algebras-ii p.39
Convention: a simple graph, as all edges have the weight one; the vertices are numbered as in `PointedGraph.threeArmTree`: the common vertex is `p`, the arms are `p - 1, …, 0`, then `p + 1, …, p + q`, then `p + q + 1, …, p + q + r`. -/
def tree (p q r : ℕ) : SimpleGraph (Fin (p + q + r + 1)) :=
  SimpleGraph.fromRel fun v w => (PointedGraph.threeArmTree p q r).adj v w ≠ 0

end Published2.ThreeArmTree
