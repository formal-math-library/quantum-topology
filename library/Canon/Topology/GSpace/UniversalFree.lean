/-
Universal free `G`-spaces: the models of `EG` for a topological group `G`.
-/
import Canon.Topology.GSpace.FreeCellComplex
import Mathlib.Topology.Homotopy.Contractible

/-!
# Universal free `G`-spaces

For a topological group `G`, the symbol `EG` denotes a free `G`-cell complex whose underlying
space is contractible.  Such a `G`-space is not unique, only unique up to equivariant homotopy
equivalence; the definition here is the property of a `G`-space to be one.

## Main definitions

* `TopGSpace.IsUniversalFree G E`: the `G`-space `E` is a free `G`-cell complex with
  contractible underlying space, a model of `EG`.
-/

universe u

open CategoryTheory

namespace TopGSpace

/-- A model of `EG`, the universal free `G`-space of a topological group `G`: a `G`-space `E`
which is a free `G`-cell complex, built from the empty `G`-space by attaching cells
`G × ∂Dⁿ ⟶ G × Dⁿ`, and whose underlying topological space, without the action, is
contractible.

See more: dugger-hocolim-primer p.63
Convention: `EG` is read as a property of a `G`-space: a chosen `EG` is any `G`-space `E` with `IsUniversalFree G E`; `G`-spaces have a jointly continuous left action (`TopGSpace G`); the free cell complexes are those of `TopGSpace.IsFreeCellComplex`, with cells `G × Dⁿ` only, `n ≥ 0`; contractible means homotopy equivalent to a point. -/
def IsUniversalFree (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (E : TopGSpace G) : Prop :=
  IsFreeCellComplex G E ∧ ContractibleSpace E.obj.V

end TopGSpace
