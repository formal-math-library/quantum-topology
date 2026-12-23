import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
import Mathlib.Topology.ContinuousMap.Basic

universe u v

namespace Topology

variable {α : Type u} {β : Type v} [TopologicalSpace α] [TopologicalSpace β]

/-- `f` is continuous on compact Hausdorff probes: for every compact Hausdorff space `K` in the
universe of `α` and every continuous `p : K → α`, the composite `f ∘ p` is continuous.

A library device, not a notion printed in the sources. May's topological sources work in
compactly generated spaces (May, p. 6). A map out of a product is then asked continuous on the
compactly generated product, which is this clause on Mathlib's plain product; plain continuity
is stronger in general.

Regime: arbitrary topological spaces. The probes lie in the universe of the domain because
Mathlib's k-ification `TopologicalSpace.compactlyGenerated.{u}` and `CompactlyGeneratedSpace.{u}`
test against compact Hausdorff spaces of the domain's universe `u`: with that universe the clause
is continuity out of the k-ification (`continuousOnProbes_iff_continuous_compactlyGenerated`),
and a structure field that states it needs no universe of its own.
See more: May, The geometry of iterated loop spaces, p. 6.
Catalogue: infrastructure. -/
def ContinuousOnProbes (f : α → β) : Prop :=
  ∀ (K : Type u) [TopologicalSpace K] [CompactSpace K] [T2Space K] (p : C(K, α)),
    Continuous (f ∘ p)

end Topology
