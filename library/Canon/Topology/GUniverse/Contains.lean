import Canon.Topology.GUniverse

/-!
# The representations contained in a `G`-universe

An indexing `G`-space in a `G`-universe `U` is a finite-dimensional `G`-invariant subspace of
`U`, with the inner product and the action of `G` restricted from `U`. The collection `V(U)`
consists of the real `G`-inner product spaces that are isomorphic to an indexing `G`-space
in `U`.

## Main definitions

* `Topology.GUniverse.Contains 𝒰 ρ`: the space of the orthogonal representation `ρ` of `G`
  belongs to the collection `V(U)` of the universe `𝒰`.
-/

namespace Topology.GUniverse

/-- The collection `V(U)` of a `G`-universe `U`. A real `G`-inner product space, that is, a
real inner product space `V` with an action `ρ` of `G` by linear isometries, belongs to `V(U)`
when it is isomorphic as a `G`-inner product space to an indexing `G`-space in `U`: there are a
finite-dimensional `G`-invariant subspace `W` of `U`, with the inner product and the action of
`G` restricted from `U`, and a linear isometric isomorphism of `V` onto `W` that commutes with
the actions of `G`.

Convention: `G` is any group with a topology, not only a compact Lie group; that `V` has finite dimension and that `G` acts continuously on `V` is not asked of `ρ`, since both follow from the isomorphism, so that an action on a space of infinite dimension or a discontinuous action does not belong to `V(U)`.

See more: mandell-may-equivariant-orthogonal p.34
See more: mandell-may-equivariant-orthogonal p.34 -/
def Contains {G : Type*} [Group G] [TopologicalSpace G]
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ρ : G →* (V ≃ₗᵢ[ℝ] V)) : Prop :=
  ∃ W : Submodule ℝ U, FiniteDimensional ℝ W ∧ (∀ g, ∀ w ∈ W, 𝒰.act g w ∈ W) ∧
    ∃ e : V ≃ₗᵢ[ℝ] W, ∀ g v, (e (ρ g v) : U) = 𝒰.act g (e v)

end Topology.GUniverse
