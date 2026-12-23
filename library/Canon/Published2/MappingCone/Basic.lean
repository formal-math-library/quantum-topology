/-
The reduced mapping cone of a map of based spaces.
-/
import Canon.Topology.Homotopy.Puppe

/-!
# The reduced mapping cone

The reduced mapping cone, or homotopy cofibre, of a map `f : X → Y` of based spaces is
`Y ∪_f CX`: the reduced cone `CX` on `X` is attached to `Y` along `f`.

## Main definition

* `Published2.MappingCone.reducedMappingCone f`: the reduced mapping cone.
-/

namespace Published2.MappingCone

universe u

/-- The **reduced mapping cone** `C_f = Y ∪_f CX` of a map `f : X → Y` of based spaces, also called
its homotopy cofibre.  It is the quotient of the disjoint union of `X × [0, 1]` and `Y` in which
`(x, 0)` is glued to `f x`, and the points `(x, 1)` and `(*, t)`, for the base point `*` of `X`, are
glued to the base point of `Y`, which is the base point of the cone.

See more: schwede-symmetric-spectra p.26
Convention: the interval has base point 1 here and 0 in the source, so that the ends of the cone are exchanged; any topological spaces, with the usual product and quotient topologies. -/
def reducedMappingCone {X Y : PointedTopCat.{u}} (f : X ⟶ Y) : PointedTopCat.{u} :=
  PointedTopCat.homotopyCofiber f

end Published2.MappingCone
