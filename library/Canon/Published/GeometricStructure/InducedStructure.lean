import Canon.Geometry.GX.Structure
import Mathlib.Topology.IsLocalHomeomorph

/-!
# Induced `(G, X)`-structures

A local homeomorphism `f : N → M` into a `(G, X)`-manifold `M` makes `N` a `(G, X)`-manifold, in
exactly one way so that `f` preserves the structures. In this way a covering space of a
`(G, X)`-manifold is a `(G, X)`-manifold, and so is every space with a local homeomorphism into the
model space `X`.

## Main definitions

* `Published.GeometricStructure.IsInduced T S hf`: the `(G, X)`-structure `T` on `N` is the one
  induced by the local homeomorphism `f : N → M` from the `(G, X)`-structure `S` on `M`.
-/

namespace Published.GeometricStructure

open Topology GX

/-- The `(G, X)`-structure `T` on `N` is induced by the local homeomorphism `f : N → M` from the
`(G, X)`-structure `S` on `M`: the map `f` preserves the structures. This means that near each point
`x` of `N`, for every chart `φ` of `T` at `x` and every chart `ψ` of `S` at `f x`, the map `ψ ∘ f`
is `φ` followed by the action of an element of `G`.

When `M` is the model space `X` with the structure for which the identity is a chart, `T` is the
structure pulled back along the local homeomorphism `f : N → X`: its charts are, near each point,
`f` followed by the action of an element of `G`.

See more: purcell-hyperbolic-knot-theory p.73 ; thurston-gt3m-notes p.45 -/
def IsInduced {G X M N : Type*} [Group G] [MulAction G X] [TopologicalSpace X]
    [TopologicalSpace M] [TopologicalSpace N] (T : Structure G X N) (S : Structure G X M)
    {f : N → M} (_hf : IsLocalHomeomorph f) : Prop :=
  ∀ x : N, ∀ φ ∈ T.atlas, x ∈ φ.source → ∀ ψ ∈ S.atlas, f x ∈ ψ.source →
    ∃ g : G, ∀ᶠ y in 𝓝 x, ψ (f y) = g • φ y

end Published.GeometricStructure
