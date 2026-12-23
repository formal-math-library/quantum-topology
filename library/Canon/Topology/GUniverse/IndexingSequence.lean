import Canon.Topology.GUniverse

/-!
# Indexing sequences in a `G`-universe

An indexing space in a `G`-universe `U` is a finite-dimensional `G`-invariant subspace of `U`.
An indexing sequence in `U` is an expanding sequence of indexing spaces that starts with the
zero subspace and exhausts `U`.

## Main definitions

* `Topology.GUniverse.IndexingSequence 𝒰`: the indexing sequences in the universe `𝒰`.
-/

namespace Topology.GUniverse

/-- An indexing sequence in a `G`-universe `U`: a sequence `A 0`, `A 1`, … of indexing spaces
in `U`, that is, of finite-dimensional `G`-invariant subspaces of `U`, which is expanding,
`A i ≤ A (i + 1)` for every `i`, whose initial term `A 0` is the zero subspace and whose union
is all of `U`.

See more: lms-equivariant-stable p.11
See more: lms-equivariant-stable p.11 -/
structure IndexingSequence {G : Type*} [Group G] [TopologicalSpace G]
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] (𝒰 : GUniverse G U) where
  /-- The terms `A i` of the sequence. -/
  toFun : ℕ → Submodule ℝ U
  /-- Every term has finite dimension. -/
  finiteDimensional : ∀ i, FiniteDimensional ℝ (toFun i)
  /-- Every term is `G`-invariant. -/
  act_mem : ∀ i g, ∀ v ∈ toFun i, 𝒰.act g v ∈ toFun i
  /-- The sequence is expanding. -/
  le_succ : ∀ i, toFun i ≤ toFun (i + 1)
  /-- The initial term is the zero subspace. -/
  zero_eq : toFun 0 = ⊥
  /-- The union of the terms is all of `U`. -/
  iUnion_eq : ⋃ i, (toFun i : Set U) = Set.univ

end Topology.GUniverse
