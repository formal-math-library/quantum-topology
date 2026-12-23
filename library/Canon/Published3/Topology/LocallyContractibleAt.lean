import Mathlib.Topology.Homotopy.LocallyContractible

/-!
# Local strong contractibility at a point

## Main definitions

* `Published3.IsLocallyStronglyContractibleAt x`: every neighbourhood of `x` contains one that
  contracts to `x` in it, with `x` fixed.
-/

open Topology

namespace Published3

variable {X : Type*} [TopologicalSpace X]

/-- The space `X` is **locally strongly contractible** at the point `x`: every neighbourhood `U` of
`x` contains a neighbourhood `V` of `x` whose inclusion into `U` is homotopic, by a homotopy that
does not move `x`, to the constant map with value `x`. Local contractibility in the sense of Borsuk,
that of Mathlib's `LocallyContractibleSpace`, does not ask that `x` stays fixed.

See more: standard notion (Guilbault, Ends, shapes, and boundaries in manifold topology and geometric group
theory, arXiv:1210.6741 (after Eda, Kawamura, 2000))
Convention: this is strong contractibility at `x` in arbitrarily small neighbourhoods, which need not be open. -/
def IsLocallyStronglyContractibleAt (x : X) : Prop :=
  ∀ (U : Set X) (hU : U ∈ 𝓝 x), ∃ (V : Set X) (hVU : V ⊆ U), V ∈ 𝓝 x ∧
    (ContinuousMap.inclusion hVU).HomotopicRel (ContinuousMap.const V ⟨x, mem_of_mem_nhds hU⟩)
      (Subtype.val ⁻¹' {x})

end Published3
