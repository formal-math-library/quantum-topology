/-
Rooted forests among the Jacobi diagrams.
-/
import Canon.Jacobi.TreeDiagram

/-!
# Rooted forests

A rooted tree is a tree one leg of which, the root, is marked by a colour of its own; the other legs
are its leaves. A disjoint union of rooted trees is a rooted forest. When the colour of the roots is
traded for a directed line, along which the roots then lie, the forest becomes a planted forest.

## Main definitions

* `Published3.IsRootedForest z D`: the diagram `D` is a forest whose roots are its legs at `z`.
-/

namespace Published3

open Jacobi

/-- The Jacobi diagram `D` is a **rooted forest** with its roots at the site `z`: its graph has no
cycle, and every connected component of the graph has exactly one leg at `z`, the root of this
component.  The site `z` is a colour of free legs or a component of the skeleton, along which the
roots are planted.  The legs at the other sites are the leaves, and there may be none of them, or
none of the trivalent vertices, in a component.  The condition is that from every vertex and every
leg exactly one leg at `z` can be reached along the edges.

See more: bgrt-aarhus-integral-rational p.66
Convention: the empty diagram is a rooted forest without trees; a single edge with one end at `z` is a rooted tree. -/
def IsRootedForest {S : Type} (z : S) (D : TangleDiagram S) : Prop :=
  ¬ D.graph.HasCycle ∧
    ∀ a : D.V ⊕ D.L, ∃! l : D.L, l ∈ D.legs z ∧ D.graph.Linked a (Sum.inr l)

end Published3
