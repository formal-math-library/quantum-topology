import Canon.Topology.PrincipalBundle
import Canon.Topology.UniversalPrincipalBundle
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Classifying maps of principal bundles

Let `G` be a topological group and `π : EG → BG` a universal principal `G`-bundle.  A
morphism of bundles from a principal `G`-bundle `p : E → M` into `π` is a continuous map of total
spaces that commutes with the actions of `G`.  It descends to a map of bases `M → BG`, and the
maps of bases obtained in this way are the classifying maps of `p`.

## Main definitions

* `IsPrincipalBundle.IsClassifyingMap G π p γ`: the map `γ` from the base of the principal
  `G`-bundle `p` to the base of the universal principal `G`-bundle `π` is a classifying map of `p`.

## Implementation notes

The action of the group on a total space is a left action, as in `IsPrincipalBundle` and in
`IsUniversalPrincipalBundle`.  A universal principal bundle is a numerable principal bundle with
contractible total space; that every principal bundle over a manifold has a morphism of bundles
into it, and that two such morphisms are homotopic through morphisms of bundles, is proved in
`Canon.Lemmas.Topology.EquivariantGluing`, and the resulting facts on classifying maps in
`Canon.Lemmas.Topology.ClassifyingMap`.
-/

/-- The continuous map `γ : M → BG` is a classifying map of the principal `G`-bundle
`p : E → M`, with respect to the universal principal `G`-bundle `π : EG → BG`: there is a
morphism of bundles from `p` into `π`, that is, a continuous map `f : E → EG` with
`f (g • e) = g • f e`, whose map of bases is `γ`, so that `π (f e) = γ (p e)` for every point
`e` of `E`.  Each morphism of bundles into `π` determines one classifying map.

See more: standard textbooks
Convention: includes that π is a universal principal bundle and p a principal bundle; left actions, as in `IsPrincipalBundle`; the base of p is any space, the source's being manifolds; a bundle has many classifying maps, one for each of its morphisms of bundles into π. -/
def IsPrincipalBundle.IsClassifyingMap (G : Type*) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {EG BG : Type*} [TopologicalSpace EG] [TopologicalSpace BG]
    [MulAction G EG] (π : EG → BG) {E M : Type*} [TopologicalSpace E] [TopologicalSpace M]
    [MulAction G E] (p : E → M) (γ : C(M, BG)) : Prop :=
  IsUniversalPrincipalBundle G π ∧ IsPrincipalBundle G p ∧
    ∃ f : C(E, EG), (∀ (g : G) (e : E), f (g • e) = g • f e) ∧ ∀ e : E, π (f e) = γ (p e)
