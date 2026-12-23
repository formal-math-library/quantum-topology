import Mathlib.Topology.Connected.PathConnected

/-!
# Crosscuts

A crosscut of a domain is a simple arc that runs through the domain from one boundary point to
another. A crosscut of a Jordan domain divides it into two Jordan domains.

## Main definitions

* `Published2.PlaneTopology.IsCrosscut D L`: the set `L` is a crosscut of the set `D`.
-/

namespace Published2.PlaneTopology

variable {X : Type*} [TopologicalSpace X]

/-- The subset `L` of the space `X` is a **crosscut** of the subset `D`: it is a simple arc, the
image of an injective path, whose two ends lie on the boundary of `D` and all of whose other points
lie in the interior of `D`. The sets `D` of interest are the domains of the plane or the sphere.

See more: standard textbooks
Convention: the two ends are different points, and they belong to the crosscut; `D` need not be open or connected, and `X` is any space. -/
def IsCrosscut (D L : Set X) : Prop :=
  ∃ (a b : X) (γ : Path a b), Function.Injective γ ∧ Set.range γ = L ∧
    a ∈ frontier D ∧ b ∈ frontier D ∧ L \ {a, b} ⊆ interior D

end Published2.PlaneTopology
