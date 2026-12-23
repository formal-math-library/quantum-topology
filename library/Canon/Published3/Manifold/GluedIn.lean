/-
Removing a closed subset of a manifold and gluing in another manifold.
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Removing a subset of a manifold and gluing in another manifold

In surgery one removes a closed subset `K` of a manifold `P` and glues in a manifold `C` along an
open subset of `C`, the complement of a subset `Z`, which is embedded in `P ∖ K`.  The result is a
manifold in which `Z` has taken the place of `K`.  For example `K` is an embedded sphere with a
product neighbourhood, and `C` is the product of an open ball and a sphere.

## Main definition

* `Published3.IsGluedIn I J L K Z κ f i`: by the maps `f` and `i`, the manifold `Q` is `P` with `K`
  removed and `C` glued in along `κ`.
-/

open Set Function
open scoped Manifold ContDiff

namespace Published3

/-- The smooth manifold `Q` is obtained from the smooth manifold `P` by **removing** the closed
subset `K` and **gluing in** the manifold `C` along the map `κ`, which embeds the complement of `Z`
in `C` as an open subset of `P ∖ K`.  This is expressed by the maps `f` and `i`: they embed `P ∖ K`
and `C` as open subsets of `Q`, which together cover `Q`, and a point `x` of `P ∖ K` and a point `z`
of `C` are the same point of `Q` exactly if `z` is not in `Z` and `κ z = x`.

In Milnor's definition of surgery `K` is the sphere `φ (Sᵖ × 0)` for an embedding `φ` of
`Sᵖ × Dᵐ⁺¹`, the manifold `C` is the product of the open ball of dimension `p + 1` and `Sᵐ`, with
`Z = 0 × Sᵐ`, and `κ (θ u, v) = φ (u, θ v)` for unit vectors `u` and `v` and `0 < θ < 1`.

See more: gmtw-homotopy-type-cobordism p.27
Original citation: Milnor, A procedure for killing homotopy groups of differentiable manifolds.
See more: Massuyeau, Spin Borromean surgeries, arXiv:math/0104065, Definition 2 (after Milnor, 1961)
Convention: a predicate on a given manifold `Q` with its two maps, which determine it up to diffeomorphism; the values of `f` on `K` and of `κ` on `Z` are not used; the three manifolds may have different models, and boundary. -/
structure IsGluedIn {E H E' H' E'' H'' P C Q : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace C] [ChartedSpace H' C]
    [TopologicalSpace Q] [ChartedSpace H'' Q] (I : ModelWithCorners ℝ E H)
    (J : ModelWithCorners ℝ E' H') (L : ModelWithCorners ℝ E'' H'') (K : Set P) (Z : Set C)
    (κ : C → P) (f : P → Q) (i : C → Q) : Prop where
  /-- The subset is closed. -/
  isClosed : IsClosed K
  /-- The complement of the subset is an open part of the result. -/
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn I L ∞ f Kᶜ
  /-- It is embedded. -/
  injOn : InjOn f Kᶜ
  /-- The manifold that is glued in is an open part of the result. -/
  isLocalDiffeomorph : IsLocalDiffeomorph J L ∞ i
  /-- It is embedded. -/
  injective : Injective i
  /-- The two parts cover the result. -/
  union_eq_univ : f '' Kᶜ ∪ range i = univ
  /-- The gluing map goes to the complement of the subset. -/
  mapsTo : MapsTo κ Zᶜ Kᶜ
  /-- The two parts meet in the points which the gluing map identifies. -/
  apply_eq_iff : ∀ x ∉ K, ∀ z, f x = i z ↔ z ∉ Z ∧ κ z = x

end Published3
