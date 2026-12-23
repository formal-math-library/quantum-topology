/-
Eilenberg–MacLane spaces of type `K(G, 1)`.
-/
import Mathlib.Topology.Homotopy.HomotopyGroup

/-!
# Eilenberg–MacLane spaces of type `K(G, 1)`

A path-connected space is an Eilenberg–MacLane space of type `K(G, 1)` when its fundamental
group is isomorphic to `G` and all its higher homotopy groups are trivial.  A space `X` that is
a `K(G, 1)` for `G` its own fundamental group is also called aspherical.

## Main definitions

* `IsEilenbergMacLaneOneB G X`: the space `X` is an Eilenberg–MacLane space of type `K(G, 1)`.
-/

open scoped Topology

/-- The topological space `X` is an Eilenberg–MacLane space of type `K(G, 1)` for the group `G`:
it is path-connected, and at every base point `x` its fundamental group is isomorphic to `G`
and its homotopy groups `π_n(X, x)` are trivial for all `n ≥ 2`.

See more: afw-3-manifold-groups p.32
Convention: the space is path-connected, which the source's standing conventions assume, and the conditions on the homotopy groups are imposed at every base point. -/
def IsEilenbergMacLaneOneB (G : Type*) [Group G] (X : Type*) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧
    ∀ x : X, Nonempty (FundamentalGroup X x ≃* G) ∧ ∀ n ≥ 2, Subsingleton (π_ n X x)
