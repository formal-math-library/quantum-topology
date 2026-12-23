/-
Stable properties of smooth maps.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Stable properties of smooth maps

A property of smooth maps is stable if a small deformation does not destroy it: in a smooth family
of maps it holds for all parameters near one for which it holds.  When the source is compact,
immersions, embeddings, local diffeomorphisms and maps transverse to a closed submanifold are such
classes of maps.

## Main definitions

* `Published2.StableProperty.IsStable V I J A P`: the property `P` is stable in the families with
  parameters in `V`, relative to the set `A`.
-/

open scoped Manifold ContDiff Topology

namespace Published2.StableProperty

variable (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] {ι : Type*}

/-- The property `P` of smooth maps from `M` to `N`, or of tuples `f i` of such maps, is **stable**
relative to the subset `A` of `M`.  This means: let `F v i : M → N` be maps that depend smoothly on
`x` in `M` and on a parameter `v` in the space `V`, and whose values on `A` do not change with `v`.
If the tuple `F 0` has the property, then `F v` has it for all `v` near `0`.

Original citation: Guillemin, Pollack, Differential Topology.
See more: Ahmadi, A remark on stability and the D-topology of mapping spaces, arXiv:2305.18129,
Definition 1.2
Convention: the source has one map, a homotopy, so a real parameter, and no set `A`; here there may be several maps, parameters in any normed space and points that are kept fixed. -/
def IsStable (A : Set M) (P : (ι → M → N) → Prop) : Prop :=
  ∀ F : V → ι → M → N,
    (∀ i, ContMDiff (𝓘(ℝ, V).prod I) J ∞ fun p : V × M => F p.1 i p.2) →
    (∀ v i, Set.EqOn (F v i) (F 0 i) A) → P (F 0) → ∀ᶠ v in 𝓝 0, P (F v)

end Published2.StableProperty
