/-
Pointed Eilenberg–MacLane spaces with an identification of the fundamental group.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Canon.Topology.EilenbergMacLane

/-!
# Pointed Eilenberg–MacLane spaces

A pointed `K(G, 1)` is a `K(G, 1)` space with a base point, at which the fundamental group is
identified with `G` by a given isomorphism.

## Main definitions

* `PointedEilenbergMacLaneOne G X x`: the structures of a pointed `K(G, 1)` on `(X, x)`.
-/

/-- The pointed space `(X, x)` as a **pointed Eilenberg–MacLane space `K(G, 1)`**: `X` is a
`K(G, 1)` and the fundamental group `π₁(X, x)`, with concatenation of loops as product, is
identified with `G` by a given isomorphism.

See more: turaev-virelizier-3-dimensional-homotopy p.2
Convention: the identification of π₁(X, x) with G, implicit in the name K(G, 1), is part of the data; in π₁ the product αβ runs α first; K(G, 1) spaces are path-connected. -/
structure PointedEilenbergMacLaneOne (G : Type*) [Group G] (X : Type*) [TopologicalSpace X]
    (x : X) where
  /-- The space is a `K(G, 1)`. -/
  isEilenbergMacLaneOne : IsEilenbergMacLaneOneB G X
  /-- The identification of the fundamental group at the base point with `G`. -/
  fundamentalGroupEquiv : FundamentalGroup.Concat X x ≃* G
