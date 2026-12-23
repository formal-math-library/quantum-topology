/-
Properly embedded surfaces without closed components.
-/
import Mathlib.Topology.Connected.Basic

/-!
# Surfaces without closed components

A surface that is properly embedded in a manifold has its boundary on the boundary of the manifold.
It may have closed components, which do not reach the boundary.  Surfaces without closed components
are also called open.

## Main definition

* `Published2.HasNoClosedComponents S B`: every component of the surface `S` reaches the boundary
  `B` of the manifold.
-/

namespace Published2

variable {X : Type*} [TopologicalSpace X]

/-- The surface `S` in a manifold with the boundary `B`, properly embedded so that its own boundary
is `S ∩ B`, has **no closed components**, or is *open*: every connected component of `S` has
boundary, that is, it meets `B`.

See more: juhasz-floer-homology-surface p.2
Convention: `S` and `B` may be any subsets of a topological space; a surface that does not lie in a manifold is taken in itself, with its own boundary as `B`. -/
def HasNoClosedComponents (S B : Set X) : Prop :=
  ∀ x ∈ S, (connectedComponentIn S x ∩ B).Nonempty

end Published2
