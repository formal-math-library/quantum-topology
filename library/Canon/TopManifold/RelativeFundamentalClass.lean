/-
The relative fundamental class of a manifold with boundary, in singular homology.
-/
import Canon.TopManifold.Boundary
import Canon.TopManifold.ROrientation

/-!
# Relative fundamental classes

Let `M` be a compact manifold of dimension `n` with boundary `∂M` and `R` a commutative ring.
An `R`-orientation of `M` is an `R`-orientation `μ` of the interior `M ∖ ∂M`, a manifold without
boundary.  A relative fundamental class of `M` for `μ` is a class of `H_n(M, ∂M; R)` which
restricts to `μ_x` at every interior point `x`: its image in `H_n(M, M ∖ {x}; R)` is the image of
the generator `μ_x` of `H_n(M ∖ ∂M, M ∖ ∂M ∖ {x}; R)` under the map induced by the inclusion of
the interior, which is an isomorphism by excision of the boundary.

## Main definitions

* `TopManifold.manifoldBoundary n M`: the boundary of `M` as a manifold of dimension `n`, which
  is empty in dimension `0`.
* `TopManifold.IsRelativeFundamentalClass μ z`: the class `z` of `H_n(M, ∂M; R)` is a relative
  fundamental class of `M` for the `R`-orientation `μ` of the interior of `M`.
-/

open AlgebraicTopology Set

universe u v

namespace TopManifold

/-- The boundary `∂M` of the space `M`, seen as a manifold of dimension `n`: the set
`TopManifold.boundary n M` of its boundary points in positive dimension, and the empty set in
dimension `0`, where there is no half-space and no boundary point. -/
def manifoldBoundary : (n : ℕ) → (M : Type u) → [TopologicalSpace M] → Set M
  | 0, _, _ => ∅
  | n + 1, M, _ => boundary (n + 1) M

/-- The class `z` of `H_n(M, ∂M; R)` is a **relative fundamental class** of the manifold `M` of
dimension `n` with boundary `∂M`, for the `R`-orientation `μ` of the interior `M ∖ ∂M` and a
commutative ring `R`: at every interior point `x` the class `z` restricts to the generator
`μ_x`.  Here the restriction of `z` is its image under the map
`H_n(M, ∂M; R) → H_n(M, M ∖ {x}; R)` induced by the inclusion of pairs, and it is compared with
`μ_x`, a class of `H_n(M ∖ ∂M, M ∖ ∂M ∖ {x}; R)`, through the map
`H_n(M ∖ ∂M, M ∖ ∂M ∖ {x}; R) → H_n(M, M ∖ {x}; R)` induced by the inclusion of the interior,
which is the excision isomorphism when `M` is a manifold.

See more: standard textbooks
Convention: M may be any space and n any natural number; ∂M is TopManifold.boundary in positive dimension and empty in dimension 0. Neither compactness nor a manifold hypothesis is imposed: off the source's domain the definition reads as stated, an equality of two images in H_n(M, M ∖ {x}; R). -/
def IsRelativeFundamentalClass {R : Type v} [CommRing R] {n : ℕ} {M : Type u}
    [TopologicalSpace M] (μ : ROrientation R n ↥(manifoldBoundary n M)ᶜ)
    (z : relativeHomology R (univ : Set M) (manifoldBoundary n M) (subset_univ _) n) : Prop :=
  ∀ x : ↥(manifoldBoundary n M)ᶜ,
    (relativeHomology.map R (ContinuousMap.id M) (subset_univ (manifoldBoundary n M))
      (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
      (fun _ hy hyx => x.2 (mem_singleton_iff.1 hyx ▸ hy)) n).hom z =
    (relativeHomology.map R
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥(manifoldBoundary n M)ᶜ, M))
      (subset_univ ({x}ᶜ : Set ↥(manifoldBoundary n M)ᶜ)) (subset_univ ({(x : M)}ᶜ : Set M))
      (mapsTo_univ _ _) (fun _ hy hyx => hy (Subtype.ext hyx)) n).hom (μ.toFun x).val

end TopManifold
