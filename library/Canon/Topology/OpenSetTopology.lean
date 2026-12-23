import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Lattice

/-!
# Topological spaces by their open sets

A topology on a set given by its family of open sets, with the axioms stated for finite
intersections and arbitrary unions. `Sanity.lean` identifies these structures with Mathlib's
`TopologicalSpace`.
-/

/-- The structure of a topological space on the set `X`: a family of subsets of `X`, the open
sets (`IsOpen U` says that `U` belongs to the family), such that the intersection of every
finite collection of open sets is open, the union of every collection of open sets is open, and
both the empty set and `X` are open.
See more: standard textbooks -/
structure OpenSetTopology (X : Type*) where
  /-- Membership in the family of open sets. -/
  IsOpen : Set X → Prop
  /-- A finite collection of open sets has an open intersection. -/
  isOpen_sInter : ∀ S : Set (Set X), S.Finite → (∀ U ∈ S, IsOpen U) → IsOpen (⋂₀ S)
  /-- A collection of open sets, of any size, has an open union. -/
  isOpen_sUnion : ∀ S : Set (Set X), (∀ U ∈ S, IsOpen U) → IsOpen (⋃₀ S)
  /-- The empty set is open. -/
  isOpen_empty : IsOpen ∅
  /-- The whole set is open. -/
  isOpen_univ : IsOpen Set.univ
