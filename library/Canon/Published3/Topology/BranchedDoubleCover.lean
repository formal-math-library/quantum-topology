/-
Double covers of a topological space branched along a subset.
-/
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Branched double covers

A double cover of a space `X` branched along a subset `B`, such as a link in the 3-sphere or a
properly embedded surface in the 4-ball, has two points over each point off `B` and one point over
each point of `B`; on a small path around `B` one passes from one of the two points to the other.

## Main definition

* `Published3.IsBranchedDoubleCover p B`: the map `p` is a double cover branched along `B`.
-/

namespace Published3

open Topology

variable {M X : Type*} [TopologicalSpace M] [TopologicalSpace X]

/-- The map `p : M → X` of topological spaces is a **double cover of `X` branched along** the subset
`B` of `X`.  This means that `p` is proper and

* away from `B` it is a covering with two sheets;
* each point `b` of `B` has exactly one preimage, and the two sheets are not separate near `b`: for
  no neighbourhood `U` of `b` is there a continuous section of `p` over `U ∖ B`.

By the last condition the complement of `B` is dense.  In the main case `X` is a manifold, possibly
with boundary, and `B` is a properly embedded submanifold of codimension two.  Then `M` is a
two-sheeted covering of `X ∖ B` in which each small circle around `B` lifts to a path that is not
closed, completed by one point for each point of `B`.

See more: standard textbooks -/
def IsBranchedDoubleCover (p : M → X) (B : Set X) : Prop :=
  IsProperMap p ∧ (∀ x ∉ B, IsEvenlyCovered p x (Fin 2)) ∧
    ∀ b ∈ B, (∃! y, p y = b) ∧
      ∀ U ∈ 𝓝 b, ¬ ∃ s : X → M, ContinuousOn s (U \ B) ∧ ∀ x ∈ U \ B, p (s x) = x

end Published3
