import Mathlib.Topology.Connected.Basic

/-!
# Complementary domains

A closed set in the plane, the sphere or another surface cuts it into the components of its
complement. For a Jordan curve there are two of them, for a graph they are its faces.

## Main definitions

* `Published2.PlaneTopology.IsComplementaryDomain K U`: the set `U` is a component of the complement
  of the set `K`.
-/

namespace Published2.PlaneTopology

variable {X : Type*} [TopologicalSpace X]

/-- The subset `U` of the space `X` is a **complementary domain** of the subset `K`, also called a
region or a face of `K`, when it is a connected component of the complement of `K`.

See more: standard textbooks
Convention: `K` need not be closed, and `X` is any space; `U` is not empty. -/
def IsComplementaryDomain (K U : Set X) : Prop :=
  ∃ x ∈ Kᶜ, connectedComponentIn Kᶜ x = U

end Published2.PlaneTopology
