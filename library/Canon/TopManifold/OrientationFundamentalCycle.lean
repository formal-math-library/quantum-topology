/-
Fundamental cycles of oriented topological manifolds.
-/
import Canon.TopManifold.SimplicialVolume

/-!
# Fundamental cycles for an orientation of a topological manifold

Let `M` be a space, meant as a manifold of dimension `n` without boundary, with an orientation
`μ`, a consistent choice of a generator `μ_x` of `H_n(M, M ∖ {x}; ℤ)` at each point `x`.  A
fundamental cycle for `μ` is an integral singular cycle of `M` whose class goes to `μ_x` at each
point; its class is then the fundamental class of `M`.

## Main definitions

* `TopManifold.OrientationFundamentalCycle μ`: the fundamental cycles for `μ`.
-/

open AlgebraicTopology Set

universe u

namespace TopManifold

variable {n : ℕ} {M : Type u} [TopologicalSpace M]

/-- A **fundamental cycle** of `M` for the `ℤ`-orientation `μ`: a singular `n`-chain of `M` with
integer coefficients which is a cycle, with boundary zero, and whose homology class has, at every
point `x` of `M`, the image `μ_x` in the local homology `H_n(M, M ∖ {x}; ℤ)`.  The class of such
a chain is a fundamental class of `M`, and the orientation picks its sign at each point.

See more: turaev-hqft-dimension-2-group-algebras p.5
See more: standard textbooks
Convention: integer coefficients; the cycle is to represent the fundamental class of the given orientation `μ`, described by its image `μ_x` at every point, not just by some generator; M may be any space and n any natural number, beyond the closed oriented manifolds of the sources. -/
structure OrientationFundamentalCycle (μ : ROrientation ℤ n M) where
  /-- The singular chain, a chain of `M` seen as the subspace `univ` of itself. -/
  chain : (singularChainComplexB ℤ (univ : Set M)).X n
  /-- The chain is a cycle: relative to the empty set, its boundary vanishes. -/
  isCycle : IsCycleModulo ℤ univ ∅ (empty_subset _) n chain
  /-- At each point the class of the chain is the local orientation. -/
  class_at : ∀ x : M,
    relativeHomology.ofChain ℤ univ {x}ᶜ (subset_univ _) n chain = (μ.toFun x).val

end TopManifold
