/-
Actions of a group on a tree with abelian edge stabilisers.
-/
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Abelian trees

A splitting of a group over abelian subgroups is the same as an action of the group on a tree in
which the stabilisers of the edges are abelian.

## Main definition

* `Published3.BassSerre.IsAbelianTree G T`.
-/

namespace Published3.BassSerre

/-- The tree `T`, on whose vertices the group `G` acts, is an **abelian tree** of `G`: the group
acts by automorphisms of the tree, and for every edge the elements of `G` that fix both of its ends
form an abelian subgroup.

See more: standard notion (Guirardel and Levitt, JSJ decompositions of groups, section 1.2)
Convention: inversions of edges are allowed, and the stabiliser of an edge fixes both of its ends; without inversions, as in the source, every element that keeps an edge does so. -/
def IsAbelianTree (G : Type*) [Group G] {V : Type*} [MulAction G V] (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ (∀ (g : G) (v w : V), T.Adj v w → T.Adj (g • v) (g • w)) ∧
    ∀ v w, T.Adj v w → IsMulCommutative ↥(MulAction.stabilizer G v ⊓ MulAction.stabilizer G w)

end Published3.BassSerre
