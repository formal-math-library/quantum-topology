/-
Internally and externally active elements of a base of a matroid.
-/
import Mathlib.Combinatorics.Matroid.Circuit

/-!
# Activities in a matroid

Fix a total order on the elements of a matroid.  An element of a base is internally active when it
is the least element of the cocircuit that it defines, and an element outside the base is externally
active when it is the least element of the circuit that it defines.  For the spanning trees of a
graph these are the cuts and the cycles in the expansion of the Tutte polynomial over the spanning
trees.

## Main definitions

* `Published3.Matroid.internallyActive M B`: the internally active elements of the base `B` of `M`.
* `Published3.Matroid.externallyActive M B`: the elements that are externally active for `B`.
-/

namespace Published3

namespace Matroid

variable {α : Type*} [LinearOrder α]

/-- The **internally active** elements of a base `B` of the matroid `M`, for a total order on the
elements: the elements `e` of `B` that are least in the cocircuit defined by `e`, the only cocircuit
that meets `B` in `e` alone.  When `B` is a spanning tree of a graph, this cocircuit is the cut that
the edge `e` defines: the edges `f` for which the tree with `e` replaced by `f` is a spanning tree.

See more: ellis-monaghan-merino-tutte p.7
Convention: the source treats the spanning trees of a graph, here they are the bases of any matroid; `B` is meant to be a base. -/
def internallyActive (M : Matroid α) (B : Set α) : Set α :=
  {e ∈ B | ∀ f ∈ M.fundCocircuit e B, e ≤ f}

/-- The **externally active** elements for a base `B` of the matroid `M`, for a total order on the
elements: the elements `e` outside `B` that are least in the circuit defined by `e`, the only
circuit in `B` with `e` added.  When `B` is a spanning tree of a graph, this circuit is the cycle
that the edge `e` defines.

See more: ellis-monaghan-merino-tutte p.7
Convention: the source treats the spanning trees of a graph, here they are the bases of any matroid; `B` is meant to be a base. -/
def externallyActive (M : Matroid α) (B : Set α) : Set α :=
  {e ∈ M.E \ B | ∀ f ∈ M.fundCircuit e B, e ≤ f}

end Matroid

end Published3
