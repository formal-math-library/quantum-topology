/-
Hyperbolic automorphisms of a tree.
-/
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Hyperbolic automorphisms of a tree

## Main definition

* `Published3.BassSerre.IsHyperbolic s`: the automorphism `s` of a tree fixes no vertex and inverts
  no edge.
-/

namespace Published3.BassSerre

/-- An automorphism `s` of a tree is **hyperbolic** if it fixes no vertex and inverts no edge, that
is, never exchanges the two ends of an edge.  It then acts on a line of the tree as a translation.

See more: Abért and Glasner, Generic groups acting on regular trees, arXiv:math/0702736, §2 -/
def IsHyperbolic {V : Type*} {T : SimpleGraph V} (s : T ≃g T) : Prop :=
  (∀ v, s v ≠ v) ∧ ∀ v, T.Adj v (s v) → s (s v) ≠ v

end Published3.BassSerre
