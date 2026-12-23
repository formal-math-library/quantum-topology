import Canon.Jacobi.SetLegs
import Mathlib.Data.List.OfFn

/-!
# Free legs attached to an interval in a given order

The symmetrization map of Jacobi diagrams averages over the ways of attaching the free legs of one
colour to an oriented interval. This file has the single way that belongs to an order of the legs.
-/

namespace Published2.LegPlacement

open Jacobi

/-- The legs of the colour `s` **attached to an oriented interval in a given order**. Here `D` is a
Jacobi diagram, `s` is a colour of its free legs, carried by `n` of them, and `order` is an order
of these `n` legs. The value is the diagram in which an oriented interval, a new component of the
skeleton that also bears the name `s`, has taken the place of the colour: as one runs along the
interval one meets the legs `order 0`, `order 1`, …, `order (n - 1)`, one after the other. The
graph is that of `D`, and the legs that are not of colour `s` stay where they were.

See more: bar-natan-le-thurston-wheels p.9

Convention: the components of the skeleton and the colours of free legs are the sites `S` of a `Jacobi.TangleDiagram`; the site `s` is read as a colour in `D` and as an interval in the value. -/
def onInterval {S : Type} [DecidableEq S] (D : TangleDiagram S) (s : S)
    (order : Fin (D.numLegs s) ≃ {l : D.L // l ∈ D.legs s}) : TangleDiagram S :=
  D.setLegs s (List.ofFn fun i => (order i : D.L))

end Published2.LegPlacement
