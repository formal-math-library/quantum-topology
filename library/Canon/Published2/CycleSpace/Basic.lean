/-
The cycle space of a multigraph and cycle double covers.
-/
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Graph.Basic
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The cycle space of a multigraph

The sets of edges of a graph that meet every vertex an even number of times form a vector space over
the field with two elements, with the symmetric difference as addition.  The boundaries of the faces
of a plane graph without bridges lie in it, and every edge is in two of them.

The graphs are Mathlib's `Graph α β`, with vertices in `α` and edges in `β`; loops and parallel
edges are allowed.

## Main definitions

* `Published2.CycleSpace.IsEven G F`: the finite set `F` of edges is even.
* `Published2.CycleSpace.cycleSpace G`: the cycle space of `G`.
* `Published2.CycleSpace.IsCycleDoubleCover G B`: the sets of edges `B i` are a cycle double cover
  of `G`.
-/

namespace Published2.CycleSpace

open scoped Graph

variable {α β : Type*} (G : Graph α β)

/-- The finite set `F` of edges of the multigraph `G` is **even**: every vertex has even degree in
the subgraph with the edges `F`.  A loop counts twice and so can be left out of the count.

See more: standard textbooks -/
def IsEven (F : Finset β) : Prop :=
  (F : Set β) ⊆ E(G) ∧ ∀ v, Even {e | e ∈ F ∧ G.IsNonloopAt e v}.ncard

open scoped Classical in
/-- The **cycle space** of the multigraph `G` over the field with two elements: the combinations of
edges in the kernel of the incidence matrix of `G`, whose entry at a vertex and an edge is `1` if
the vertex is one of two different ends of the edge.

See more: ellis-monaghan-merino-tutte p.10
Convention: only finite combinations of edges are considered, also if `G` is infinite. -/
noncomputable def cycleSpace : Submodule (ZMod 2) (β →₀ ZMod 2) :=
  Finsupp.supported (ZMod 2) (ZMod 2) E(G) ⊓
    LinearMap.ker (Finsupp.linearCombination (ZMod 2) fun e v =>
      if G.IsNonloopAt e v then (1 : ZMod 2) else 0)

/-- The sets of edges `B i` are a **cycle double cover** of the multigraph `G`: they are cycles, and
every edge lies in exactly two of them.

See more: standard textbooks
Convention: a cycle is any even set of edges, that is, a disjoint union of simple closed paths, and may be empty. -/
structure IsCycleDoubleCover {ι : Type*} (B : ι → Finset β) : Prop where
  /-- The members are even. -/
  isEven : ∀ i, IsEven G (B i)
  /-- Every edge lies in two members. -/
  ncard_eq_two : ∀ e ∈ E(G), {i | e ∈ B i}.ncard = 2

end Published2.CycleSpace
