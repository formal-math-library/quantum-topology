import Canon.Topology.Pseudogroup.Foliation
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Covering.Basic

/-!
# The developing map of a foliation with a transverse group structure

Let a group `J` act on a space `N` so that an element of `J` is determined by its action on any
nonempty open subset of `N`, as a real analytic diffeomorphism of a connected real analytic
manifold is, and let `H` be the pseudogroup of the restrictions of the elements of `J` to the
open subsets of `N`. Let `M` be a connected manifold with an `H`-foliation. Each chart of the
foliation, followed by the projection of `E × N` to `N`, is a transverse map from its domain to
`N`, and where two charts overlap their transverse maps differ, near each point, by an element
of `J`. So the transverse map of a chart can be continued along every path of `M` that starts
in its domain, and the continuations fit together to a map from the universal cover of `M` to
`N`, the developing map of the foliation. It is constant on the lifts of the leaves.

## Main definitions

* `Topology.Pseudogroup.Foliation.IsDevelopingMap F p φ₁ e₀ D`: the map `D` on the universal
  cover `p` is the developing map of the foliation `F` that continues the transverse map of
  the chart `φ₁` from the base point `e₀`.
-/

namespace Topology.Pseudogroup

open Topology

/-- The map `D : M' → N` is the developing map of the foliation `F` of `M`, whose transverse
structure is given by the pseudogroup of the restrictions of the elements of the group `J`
acting on `N` by homeomorphisms, obtained by continuing the transverse map of the chart `φ₁` of `F` from the base
point `e₀` of the universal cover `p : M' → M`. The transverse map of a chart `φ` of `F` is `φ`
followed by the projection of `E × N` to `N`.

* An element of `J` is determined by its action on any nonempty open subset of `N`;
* `p` is a covering map from the simply connected space `M'` onto `M`, the universal cover of
  `M`; so `M` is connected;
* `φ₁` is a chart of `F`, and its domain contains the base point `p e₀` of `M`;
* near `e₀` the map `D` is `p` followed by the transverse map of `φ₁`;
* near each point `e` of `M'`, for each chart `φ` of `F` whose domain contains `p e`, the map
  `D` is `p` followed by the transverse map of `φ` and by the action of an element of `J`.

For a path `a` of `M'` from `e₀` to `e`, the map `D ∘ a` is thus the continuation of the
transverse map of `φ₁` along the path `p ∘ a` of `M`, which on each piece of the path in the
domain of a chart is the transverse map of the chart followed by an element of `J`, and `D e`
is the value of this continuation at the end of the path; the point `e` of the universal cover
stands for the homotopy class of `p ∘ a`. Near each point the map `D` is a projection to `N` in
a chart, and it need not be a local homeomorphism.

See more: thurston-gt3m-notes p.74; thurston-gt3m-notes p.74
Convention: the universal cover of `M` is any covering map onto `M` from a simply connected space, with a base point over that of `M`; `N`, `E`, `M` may be any topological spaces and the action of `J` any action by homeomorphisms with the first clause, as analytic diffeomorphisms of a connected analytic manifold give; without that clause continuation would not be determined, and without continuity `D` would be no submersion. -/
structure Foliation.IsDevelopingMap {J N E M : Type*} [Group J] [TopologicalSpace N]
    [MulAction J N] [ContinuousConstSMul J N] [TopologicalSpace E] [TopologicalSpace M]
    (F : Foliation E (restrictions J N) M) {M' : Type*} [TopologicalSpace M']
    [SimplyConnectedSpace M'] (p : M' → M) (φ₁ : OpenPartialHomeomorph M (E × N)) (e₀ : M')
    (D : M' → N) : Prop where
  /-- Two elements of `J` that act in the same way on a nonempty open set are equal. -/
  rigid : ∀ g h : J, ∀ U : Set N, IsOpen U → U.Nonempty → (∀ y ∈ U, g • y = h • y) → g = h
  /-- The projection of the universal cover is a covering map. -/
  isCoveringMap : IsCoveringMap p
  /-- The projection of the universal cover is onto. -/
  surjective : Function.Surjective p
  /-- The chart whose transverse map is continued is a chart of the foliation. -/
  mem_charts : φ₁ ∈ F.charts
  /-- The base point lies in the domain of the chart whose transverse map is continued. -/
  mem_source : p e₀ ∈ φ₁.source
  /-- Near the base point the developing map is the transverse map that is continued. -/
  eventually_eq : ∀ᶠ e in 𝓝 e₀, D e = (φ₁ (p e)).2
  /-- Near each point the developing map is the transverse map of any chart followed by an
  element of `J`. -/
  exists_eventually_eq_smul : ∀ e : M', ∀ φ ∈ F.charts, p e ∈ φ.source →
    ∃ g : J, ∀ᶠ e' in 𝓝 e, D e' = g • (φ (p e')).2

end Topology.Pseudogroup
