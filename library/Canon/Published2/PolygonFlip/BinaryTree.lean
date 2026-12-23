/-
Binary trees and triangulations of a polygon.
-/
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Tree.Basic

/-!
# Binary trees as triangulations of a polygon

A binary tree with `m` nodes describes a triangulation of a convex polygon with `m + 2` vertices.
Its root is the triangle on the side that joins the last vertex to the first one, and the two
subtrees describe what lies behind the other two sides of this triangle. A rotation of the tree is a
diagonal flip of the triangulation.

## Main definitions

* `Published2.PolygonFlip.treeTriangles`: the triangulation given by a binary tree.
* `Published2.PolygonFlip.IsRightRotation`, `Published2.PolygonFlip.IsRotation`: rotations of binary
  trees.
-/

namespace Published2.PolygonFlip

open BinaryTree

/-- The triangles of the **triangulation of a polygon given by a binary tree**. The tree has `m`
nodes and the polygon the `m + 2` vertices `i, i + 1, …, i + m + 1`. A tree without nodes gives a
polygon with two vertices and no triangle. Otherwise the triangle at the root has the vertices `i`,
`b` and `i + m + 1`, where `b = i + l + 1` for the number `l` of nodes of the left subtree; the left
subtree triangulates the polygon with the vertices from `i` to `b` and the right subtree the one
with the vertices from `b` to `i + m + 1`.

See more: standard textbooks -/
def treeTriangles : BinaryTree Unit → ℕ → Finset (Finset ℕ)
  | nil, _ => ∅
  | node _ l r, i =>
    {{i, i + l.numNodes + 1, i + l.numNodes + r.numNodes + 2}} ∪
      (treeTriangles l i ∪ treeTriangles r (i + l.numNodes + 1))

variable {α : Type*}

/-- The binary tree `t'` is obtained from `t` by a **right rotation** at one of its nodes: at this
node the subtree `(a b) c` becomes `a (b c)`, and the rest is unchanged. This is the covering
relation of the Tamari order.

See more: loday-vallette-algebraic-operads p.501 -/
inductive IsRightRotation : BinaryTree α → BinaryTree α → Prop
  /-- A rotation at the root. -/
  | root (x y : α) (a b c : BinaryTree α) :
    IsRightRotation (node x (node y a b) c) (node y a (node x b c))
  /-- A rotation inside the left subtree. -/
  | left (x : α) {l l' : BinaryTree α} (r : BinaryTree α) :
    IsRightRotation l l' → IsRightRotation (node x l r) (node x l' r)
  /-- A rotation inside the right subtree. -/
  | right (x : α) (l : BinaryTree α) {r r' : BinaryTree α} :
    IsRightRotation r r' → IsRightRotation (node x l r) (node x l r')

/-- Two binary trees differ by a **rotation**, in one direction or the other.

See more: standard textbooks -/
def IsRotation (t t' : BinaryTree α) : Prop :=
  IsRightRotation t t' ∨ IsRightRotation t' t

end Published2.PolygonFlip
