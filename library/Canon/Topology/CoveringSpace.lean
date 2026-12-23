import Mathlib.Topology.Covering.Basic

/-!
# Covering spaces

A covering space of a topological space `B` is a topological space together with a covering map
onto `B`.  Mathlib has the property `IsCoveringMap` of a map; this file bundles a space and a
covering map defined on it, so that a covering space that is built from other data is one object.

## Main definitions

* `CoveringSpace B`: a covering space of `B`.
-/

universe u v

/-- A covering space of the topological space `B`: a topological space `Total`, the total space,
together with a map `proj` from `Total` to `B`, the covering projection, which is a covering map
in the sense of Mathlib's `IsCoveringMap`: every point of `B` has a neighbourhood whose preimage
is a disjoint union of open sets that `proj` maps homeomorphically onto the neighbourhood.  The
total space is not required to be connected, nor the projection to be onto.

Original citation: Milne (2013), Lectures on Étale Cohomology, p.25.
See more: Nicolaescu, Lectures on the Geometry of Manifolds, Definition 6.2.1; Powell, Algebraic
Topology IV; Miller, Lectures on Algebraic Topology, Definition 31.1
Convention: the base is any topological space, where a standard treatment takes a connected and locally well-behaved one; as there, the total space need not be connected and the projection need not be onto. -/
structure CoveringSpace (B : Type u) [TopologicalSpace B] where
  /-- The total space. -/
  Total : Type v
  /-- The topology of the total space. -/
  [topologicalSpace : TopologicalSpace Total]
  /-- The covering projection. -/
  proj (x : Total) : B
  /-- The projection is a covering map. -/
  isCoveringMap : IsCoveringMap proj

namespace CoveringSpace

variable {B : Type u} [TopologicalSpace B]

instance instCoeSort : CoeSort (CoveringSpace.{u, v} B) (Type v) :=
  ⟨CoveringSpace.Total⟩

instance instTopologicalSpaceTotal (E : CoveringSpace.{u, v} B) : TopologicalSpace E :=
  E.topologicalSpace

end CoveringSpace
