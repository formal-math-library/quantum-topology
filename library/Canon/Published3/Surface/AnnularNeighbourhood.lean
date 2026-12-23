/-
Annular neighbourhoods of closed curves on surfaces.
-/
import Mathlib.Analysis.Complex.Circle

/-!
# Annular neighbourhoods of curves

A simple closed curve on an oriented surface has a neighbourhood that is an annulus around it.  The
neighbourhood is given here together with its parametrisation.

## Main definitions

* `Published3.IsAnnularNeighbourhood γ b`: the map `b` parametrises an annular neighbourhood of the
  closed curve `γ`.
-/

open Topology

namespace Published3

/-- The map `b` parametrises an **annular neighbourhood** of the closed curve `γ` on the surface
`S`: it is a homeomorphism of the open annulus `S¹ × ℝ` onto an open subset of `S`, and the core
circle `S¹ × {0}` is carried to the curve, `b (z, 0) = γ z`.

See more: ozsvath-szabo-heegaard-floer-homologies p.10 ; abdiel-frohman-frobenius p.25
Convention: only the annular neighbourhood of a curve is defined, not the Dehn twist or the gluing of skeins in it; it is open and comes with its parametrisation; `S` is any topological space. -/
def IsAnnularNeighbourhood {S : Type*} [TopologicalSpace S] (γ : Circle → S) (b : Circle × ℝ → S) :
    Prop :=
  IsOpenEmbedding b ∧ ∀ z, b (z, 0) = γ z

end Published3
