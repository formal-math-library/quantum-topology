/-
The edges of a tetrahedron that a normal disc crosses.
-/
import Canon.NormalSurface.Cone

/-!
# The edges crossed by a normal disc

A normal disc in a tetrahedron separates some of the four corners from the others: a triangle cuts
off one corner, and a quadrilateral separates two corners from the other two.  It meets just the
edges that join the two sides, each in one point.

* `Published3.crossedEdges k`: the edges that the discs of type `k` cross.
-/

namespace Published3

/-- The **edges crossed by a normal disc** of type `k`, one of the seven types of normal discs in a
tetrahedron: the ordered pairs of corners of which the first is on the marked side of the disc and
the second is not.  The marked side of a triangle holds the corner that it cuts off, and that of a
quadrilateral holds the corner `0`.

See more: hass-lagarias-pippenger-complexity p.11
Convention: the corners are numbered from 0 to 3 and the types from 0 to 6, as in `NormalSurface.cutRanks`: the triangle of type `k < 4` cuts off the corner `k`. -/
def crossedEdges (k : Fin 7) : Finset (Fin 4 × Fin 4) :=
  {e | e.1.val ∈ NormalSurface.cutRanks k ∧ e.2.val ∉ NormalSurface.cutRanks k}

end Published3
