import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Eilenberg–MacLane spaces of type `(π, 1)` and universal covers

A space of type `(π, 1)` has no homotopy groups apart from the fundamental group `π`; a universal
cover is a covering with simply connected total space.
-/

namespace Canon

open Topology

/-- An Eilenberg–MacLane space of type `(π, 1)`: a space with a single non-vanishing homotopy
group, `π₁ ≅ π`. It is path connected, its fundamental group at every base point is isomorphic to
`π` and its homotopy groups in all dimensions at least two are trivial.

-/
structure IsEilenbergMacLaneSpaceOne (π : Type*) [Group π] (X : Type*) [TopologicalSpace X] :
    Prop where
  pathConnectedSpace : PathConnectedSpace X
  nonempty_mulEquiv : ∀ x : X, Nonempty (FundamentalGroup X x ≃* π)
  subsingleton_homotopyGroup : ∀ n, 2 ≤ n → ∀ x : X, Subsingleton (HomotopyGroup (Fin n) X x)

/-- A universal covering map: a surjective covering map with simply connected total space.

-/
structure IsUniversalCover {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X) :
    Prop where
  isCoveringMap : IsCoveringMap p
  surjective : Function.Surjective p
  simplyConnectedSpace : SimplyConnectedSpace E

end Canon
