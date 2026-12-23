/-
The boundary cycle of a triangulated surface.
-/
import Canon.Published2.Pseudomanifold.Boundary
import Mathlib.Data.ZMod.Defs

/-!
# The boundary cycle of a triangulated surface

When the boundary of a triangulated surface is connected, as for a triangulated disc, it is a closed
polygon: its vertices can be listed in a cyclic order in which the edges of the boundary join each
vertex to the next one.

## Main definitions

* `Published2.Pseudomanifold.IsBoundaryCycle K c`: the cyclic list `c` of vertices is the boundary
  cycle of the triangulated surface `K`.
-/

namespace Published2.Pseudomanifold

/-- The vertices `c 0, c 1, …, c (m - 1)`, numbered by the integers modulo `m`, form the **boundary
cycle** of the triangulated surface `K`: there are at least three of them, they are different, and
the edges in the boundary of `K` are exactly the edges `{c i, c (i + 1)}`, the last one
`{c (m - 1), c 0}` among them.

See more: standard textbooks
Convention: a cyclic list is a family indexed by the integers modulo its length `m`, so it has a first entry and a direction; the same condition is used for every simplicial complex `K`, whether or not it is a surface. -/
def IsBoundaryCycle {V : Type*} (K : PreAbstractSimplicialComplex V) {m : ℕ} (c : ZMod m → V) :
    Prop :=
  3 ≤ m ∧ Function.Injective c ∧
    ∀ e : Finset V, e ∈ boundary K 2 ∧ e.card = 2 ↔ ∃ i, (e : Set V) = {c i, c (i + 1)}

end Published2.Pseudomanifold
