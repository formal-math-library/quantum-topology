import Canon.Topology.GUniverse

/-!
# Indexing spaces in a `G`-universe

An indexing `G`-space in a `G`-universe `U` is a finite-dimensional subspace of `U` that the
group preserves; it inherits from `U` its inner product and an action of `G` by linear
isometries.

## Main definitions

* `Topology.GUniverse.IndexingSpace 𝒰`: the indexing `G`-spaces in the universe `𝒰`.
-/

namespace Topology.GUniverse

/-- An indexing `G`-space in a `G`-universe `U`: a finite-dimensional subspace of `U` that the
group preserves, as a real inner product space on which `G` acts by linear isometries. The
inner product is the one that the subspace inherits from `U`, and the field `act` is the action
of `G` on the subspace; it agrees with the action of `G` on `U`, so that the subspace is
`G`-invariant.

Convention: `G` is any group with a topology, not only a compact Lie group.

See more: mandell-may-equivariant-orthogonal p.34
See more: greenlees-may-equivariant-handbook p.10
See more: lms-equivariant-stable p.11
See more: mandell-may-equivariant-orthogonal p.34 -/
structure IndexingSpace {G : Type*} [Group G] [TopologicalSpace G]
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U) where
  /-- The underlying linear subspace of `U`. -/
  toSubmodule : Submodule ℝ U
  /-- The subspace has finite dimension. -/
  finiteDimensional : FiniteDimensional ℝ toSubmodule
  /-- The action of `G` on the subspace by linear isometries. -/
  act : G →* (toSubmodule ≃ₗᵢ[ℝ] toSubmodule)
  /-- The action on the subspace is restricted from `U`. -/
  act_coe : ∀ g (v : toSubmodule), (act g v : U) = 𝒰.act g v

end Topology.GUniverse
