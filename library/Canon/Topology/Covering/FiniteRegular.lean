/-
Finite regular coverings.
-/
import Canon.Topology.Covering.Deck

/-!
# Finite regular coverings

A finite regular (normal, Galois) covering is a surjective covering map with finite fibres whose
deck transformations act transitively on each fibre.

## Main definition

* `IsFiniteRegularCovering p`: the map `p` is a finite regular covering.
-/

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]

/-- A **finite regular covering**: a surjective covering map `p : E → X` with finite fibres such
that any two points of one fibre are carried one to the other by a deck transformation of `p`.

See more: koberda-santharoubane-quotients-surface-groups-homology p.1
Convention: regular means normal, that is deck transformations act transitively on each fibre; a covering is surjective; finite means that every fibre is a finite set; the total space need not be connected, which statements require separately. -/
structure IsFiniteRegularCovering (p : E → X) : Prop extends IsNormalCovering p where
  /-- The covering is surjective. -/
  surjective : Function.Surjective p
  /-- Every fibre is finite. -/
  finite_fibre : ∀ x : X, (p ⁻¹' {x}).Finite
