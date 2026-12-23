/-
The pull-back of an orientation of a topological manifold along a local homeomorphism.
-/
import Canon.Lemmas.Links3.TopManifold.LocalHomeomorph
import Canon.TopManifold.ROrientation

/-!
# The pull-back of an orientation along a local homeomorphism

A local homeomorphism `p : N → M`, for instance a covering map, between manifolds of dimension `n`
induces isomorphisms `H_n(N | x; R) ≅ H_n(M | p x; R)` of local homology.  Through them an
orientation of `M` gives an orientation of `N`.

## Main definition

* `Published3.pullbackOrientation hp μ`: the pull-back of the `R`-orientation `μ` along `p`.
-/

open AlgebraicTopology TopManifold

universe u v

namespace Published3

variable {R : Type v} [CommRing R] {n : ℕ} {N M : Type u} [TopologicalSpace N]
  [TopologicalSpace M] [T3Space M] {p : N → M}

/-- The **pull-back** `p^* μ` of an `R`-orientation `μ` of the manifold `M` of dimension `n` along a
local homeomorphism `p : N → M`, such as a covering map.  Its value at a point `x` of `N` is the
generator of `H_n(N | x; R)` that goes to the generator `μ_(p x)` of `H_n(M | p x; R)` under the
isomorphism `p_*` of local homology (`localHomologyEquiv`): for an open neighbourhood `U` of `x` on
which `p` is injective, `H_n(N | x; R)` is `H_n(U | x; R)` by excision, and `p` embeds `U` in `M`.

See more: standard textbooks
Convention: orientations are consistent families of generators of the local homology, with coefficients in any commutative ring; `M` may be any regular Hausdorff space, as every manifold is. -/
noncomputable def pullbackOrientation (hp : IsLocalHomeomorph p) (μ : ROrientation R n M) :
    ROrientation R n N where
  toFun x := ⟨(localHomologyEquiv R hp x n).symm (μ.toFun (p x)).val,
    span_localHomologyEquiv_symm_eq_top hp x (μ.toFun (p x)).span_eq_top⟩
  locally_consistent x := by
    obtain ⟨U, hU, hx, z, hz⟩ := isLocallyConsistent_localHomologyEquiv_symm hp
      (fun y => (μ.locally_consistent y).imp fun _ h => ⟨h.1, h.2.1, h.2.2.imp fun _ h => h.2⟩) x
    refine ⟨U, hU, hx, z, fun y hy => ?_, hz⟩
    rw [hz y hy]
    exact span_localHomologyEquiv_symm_eq_top hp y (μ.toFun (p y)).span_eq_top

end Published3
