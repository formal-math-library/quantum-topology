/-
Curve systems and surfaces that are dual to an action of the fundamental group on a tree.
-/
import Canon.Hyperbolic.UniversalCovering
import Canon.Published2.LocallyFlat.Bicollared
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Subsets dual to an action on a tree

Let the fundamental group of a space `X` act on a tree `T`, and let `f` be an equivariant map from
the universal cover of `X` to `T`.  The points that `f` maps to midpoints of edges form the preimage
of a subset `C` of `X`.  If `f` is transverse to the midpoints, then `C` is called dual to the
action: a surface in a 3-manifold `X`, and a system of disjoint curves with a band about each of
them in a surface `X`.

The definition records, instead of `f`, the vertex of `T` that is nearest to `f x`, for each point
`x` of the universal cover outside the preimage of `C`.

## Main definitions

* `Published2.DualSystem.IsDual U T C`: the subset `C` of the space with the universal covering `U`
  is dual to the action of the group of `U` on the tree `T`.

## See more

* Culler and Shalen, Annals of Mathematics 117 (1983), Section 2.3.
-/

open Filter Hyperbolic Topology

namespace Published2.DualSystem

universe u v w

/-- Let the fundamental group of the space `X`, as the group `U.Γ` of covering transformations of a
universal covering `U`, act on the tree `T`.  The subset `C` of `X` is **dual** to the action if
its preimage in the universal cover is the preimage of the midpoints of the edges under an
equivariant map to `T` that is transverse to the midpoints.  The map is given by the vertex `ℓ x`
that is nearest to the image of `x`.

See more: standard textbooks
Convention: `X` is any space with a universal covering; on a surface `C` is a system of disjoint curves, in a 3-manifold a surface; trivial and parallel components are allowed. -/
structure IsDual {X : Type u} [TopologicalSpace X] (U : UniversalCovering.{u, v} X) {V : Type w}
    [MulAction U.Γ V] (T : SimpleGraph V) (C : Set X) : Prop where
  /-- The graph is a tree. -/
  isTree : T.IsTree
  /-- The group acts by automorphisms of the tree. -/
  adj_smul (g : U.Γ) (a b : V) : T.Adj a b → T.Adj (g • a) (g • b)
  /-- The group acts without inversions. -/
  not_inverts (g : U.Γ) (a b : V) : T.Adj a b → ¬ (g • a = b ∧ g • b = a)
  /-- Near each of its points the subset is the middle level of a product. -/
  isLocallyBicollared : LocallyFlat.IsLocallyBicollared C
  /-- There is an equivariant labelling of the points of the universal cover by vertices that is
  locally constant outside the preimage of `C`, a closed set, and changes from one end of an edge to
  the other at each point of this preimage. -/
  exists_label : ∃ ℓ : U.E → V, (∀ (g : U.Γ) (x : U.E), ℓ (g • x) = g • ℓ x) ∧
    (∀ x, U.proj x ∉ C → ∀ᶠ y in 𝓝 x, U.proj y ∉ C ∧ ℓ y = ℓ x) ∧
    ∀ x, U.proj x ∈ C → ∃ a b, T.Adj a b ∧ map ℓ (𝓝[U.proj ⁻¹' Cᶜ] x) = 𝓟 {a, b}

end Published2.DualSystem
