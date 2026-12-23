import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Covering.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Local conditions on a space and covering maps

Two local conditions that enter the classification of covering spaces, and a few names for
covering maps.

## Main definitions

* `SemilocallySimplyConnectedSpace X`: every point has an open neighbourhood whose loops are
  null-homotopic in `X`.
* `LocallySimplyConnectedSpace X`: every point has arbitrarily small simply-connected open
  neighbourhoods.
* `IsSurjectiveCoveringMap p`: `p` is a covering map and is onto.
* `IsCoveringMap.IsFundamentalNeighborhood p V`: the open path-connected set `V` is evenly
  covered by `p`.
* `IsDoubleCover p`: `p` is a covering map with two points in every fibre.
-/

universe u v

open Topology

section LocalConditions

variable (X : Type u) [TopologicalSpace X]

/-- A space is semilocally simply connected when each point `x` lies in an open set `U` such that
the homomorphism `π₁(U, x) → π₁(X, x)` induced by the inclusion of `U` is trivial.

See more: standard textbooks -/
class SemilocallySimplyConnectedSpace : Prop where
  exists_isOpen_map_eq_one : ∀ x : X, ∃ U : Set X, ∃ hxU : x ∈ U, IsOpen U ∧
    FundamentalGroup.Concat.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
      (x := ⟨x, hxU⟩) rfl = 1

/-- A space is locally simply connected when each open neighbourhood `V` of each point `x`
contains an open set `U` with `x ∈ U` that is simply connected in the subspace topology.

See more: standard textbooks -/
class LocallySimplyConnectedSpace : Prop where
  /-- Inside every open neighbourhood of a point there is a simply-connected open neighbourhood
  of that point. -/
  exists_isOpen_simplyConnected_subset : ∀ (x : X) (V : Set X), IsOpen V → x ∈ V →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ V ∧ SimplyConnectedSpace U

end LocalConditions

section Covering

variable {E : Type u} {B : Type v} [TopologicalSpace E] [TopologicalSpace B]

/-- A covering map that is surjective.

See more: standard textbooks -/
structure IsSurjectiveCoveringMap (p : E → B) : Prop where
  isCoveringMap : IsCoveringMap p
  surjective : Function.Surjective p

/-- An open path-connected subset `V` of the base over which `p` is trivial: the preimage of `V`
is open and homeomorphic, over `V`, to the product of `V` with a discrete space. -/
def IsCoveringMap.IsFundamentalNeighborhood (p : E → B) (V : Set B) : Prop :=
  IsOpen V ∧ IsPathConnected V ∧ IsOpen (p ⁻¹' V) ∧
    ∃ (I : Type u) (_ : TopologicalSpace I), DiscreteTopology I ∧
      ∃ H : p ⁻¹' V ≃ₜ V × I, ∀ e, ((H e).1 : B) = p e

/-- A covering map each of whose fibres has exactly two points. -/
structure IsDoubleCover (p : E → B) : Prop where
  isCoveringMap : IsCoveringMap p
  card_fiber : ∀ b, Nat.card (p ⁻¹' {b}) = 2

end Covering
