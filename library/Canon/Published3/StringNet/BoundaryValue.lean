/-
Boundary values of coloured graphs.
-/
import Mathlib.Data.Finset.Defs

/-!
# Boundary values of coloured graphs

The legs of a coloured graph on a surface end on the boundary.  The points where they end, with the
colours of the legs, are the boundary value of the graph.

## Main definitions

* `Published3.BoundaryValue S C`: the boundary values with points in `S` and colours in `C`.
-/

namespace Published3

/-- A **boundary value** `V = (B, {V_b})` of coloured graphs: a finite set `B` of points and, for
every point `b` of `B`, an object `V_b`.  The boundary value of a coloured graph consists of the end
points of its legs and the colours of the legs, taken with outgoing orientation.

See more: kirillov-string-net-turaev-viro p.4
See more: kirillov-string-net-turaev-viro p.17
Convention: `S` is the boundary of the surface and `C` the spherical category, here any types; for `S` the circle these are the objects of the category of boundary values on the circle. -/
structure BoundaryValue (S C : Type*) where
  /-- The set `B` of points. -/
  points : Finset S
  /-- The object `V_b` of a point `b` of `B`. -/
  colour : points → C

end Published3
