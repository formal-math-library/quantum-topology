import Mathlib.Topology.Neighborhoods

/-!
# Neighbourhood bases

A collection of subsets of a topological space is a neighbourhood basis at a point (a fundamental
system of neighbourhoods of the point) when its members are neighbourhoods of the point and every
neighbourhood of the point contains one of them.

## Main definitions

* `TopologicalSpace.IsNhdsBasis x B`: the collection `B` is a neighbourhood basis at `x`.
-/

open Topology

namespace TopologicalSpace

variable {X : Type*} [TopologicalSpace X]

/-- The collection `B` of subsets of `X` is a neighbourhood basis at `x`, also called a fundamental
system of neighbourhoods of `x`: each member of `B` is a neighbourhood of `x`, and each
neighbourhood of `x` contains some member of `B`.

Original citation: Milne (2020), Class Field Theory, p.178.
See more: Wikipedia, Neighbourhood system; Herzig, Smooth representations of p-adic reductive groups -/
def IsNhdsBasis (x : X) (B : Set (Set X)) : Prop :=
  (∀ V ∈ B, V ∈ 𝓝 x) ∧ ∀ N ∈ 𝓝 x, ∃ V ∈ B, V ⊆ N

end TopologicalSpace
