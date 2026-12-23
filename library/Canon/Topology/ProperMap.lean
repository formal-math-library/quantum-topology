/-
Proper maps of topological spaces: continuous maps under which compact sets have compact
preimages.
-/
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Proper maps

A continuous map is called proper here when the preimage of each compact subset of its target
is compact. May uses this notion to make cohomology with compact supports contravariant: a
proper map `f : M → N` sends the complement of `f ⁻¹' L` into the complement of `L` and
`f ⁻¹' L` is again compact, so that the maps `H^*(N, N - L) → H^*(M, M - f ⁻¹' L)` assemble to a
map of the colimits over compact sets.

## Main definition

* `ContinuousMap.IsProper f`: the preimage under `f` of every compact set is compact.

Mathlib's `IsProperMap` asks instead that the map be universally closed. Every such map is
proper in the present sense, and the two notions agree for continuous maps to a Hausdorff space
whose topology is determined by its compact subsets, such as a manifold; the tests prove both
statements.
-/

namespace ContinuousMap

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- A continuous map `f : M → N` of topological spaces is *proper* if the preimage `f ⁻¹' L` of
every compact subset `L` of `N` is a compact subset of `M`.

See more: standard textbooks
Convention: this is the property of continuous maps alone; the homomorphism that a proper map induces on cohomology with compact supports is a separate construction and no part of the predicate. -/
def IsProper (f : C(M, N)) : Prop :=
  ∀ L : Set N, IsCompact L → IsCompact (f ⁻¹' L)

end ContinuousMap
