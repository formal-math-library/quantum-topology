/-
Subsets of two topological spaces with homeomorphic neighbourhoods.
-/
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Homeomorphic neighbourhoods

Two spaces look alike near a subset of each when the subsets have homeomorphic neighbourhoods.

## Main definition

* `Published2.HomeomorphicNeighbourhoods.HaveHomeomorphicNhds A B`: the subsets `A` and `B` of two
  spaces have homeomorphic neighbourhoods.
-/

namespace Published2.HomeomorphicNeighbourhoods

/-- The subsets `A` of `X` and `B` of `Y` have **homeomorphic neighbourhoods**: a homeomorphism from
an open neighbourhood of `A` onto an open subset of `Y` carries `A` onto `B`.

See more: standard textbooks
Convention: empty subsets have homeomorphic neighbourhoods if the two spaces are both empty or both non-empty. -/
def HaveHomeomorphicNhds {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (A : Set X)
    (B : Set Y) : Prop :=
  ∃ e : OpenPartialHomeomorph X Y, A ⊆ e.source ∧ e '' A = B

end Published2.HomeomorphicNeighbourhoods
