import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Connected.Basic

/-!
# Full continua

A continuum in the plane or in the two-sphere is full when it does not separate it.

## Main definition

* `Published2.IsFullContinuum K`: the subset `K` is a full continuum.
-/

namespace Published2

/-- A subset `K` of a topological space, in the sources the plane or the two-sphere, is a *full
continuum*, or non-separating continuum: it is compact, connected and not empty, and what remains
of the space when `K` is removed is connected and not empty.

See more: standard notion (J. Milnor, Dynamics in One Complex Variable)
Convention: neither the empty set nor the whole sphere is a full continuum; a single point is one. -/
structure IsFullContinuum {X : Type*} [TopologicalSpace X] (K : Set X) : Prop where
  /-- The set is compact. -/
  isCompact : IsCompact K
  /-- The set is connected. -/
  isConnected : IsConnected K
  /-- The set does not separate the space. -/
  isConnected_compl : IsConnected Kᶜ

end Published2
