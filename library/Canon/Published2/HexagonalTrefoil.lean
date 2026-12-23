/-
A trefoil knot made of six straight edges.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The hexagonal trefoil

A knotted closed polygon in space has at least six edges, and with six edges it is a trefoil.

## Main definition

* `Published2.hexagonalTrefoil`: the vertices of a hexagon in space that is a left-handed trefoil.
-/

namespace Published2

/-- The **hexagonal trefoil**: the vertices, in order, of a closed polygon with six edges in space
that is a left-handed trefoil knot.  The rotation that permutes the three coordinate axes
cyclically maps each vertex to the next but one.

See more: standard notion (Calvo, Geometric knot spaces and polygonal isotopy, arXiv:math/9904037 (after
Randell, 1988))
Convention: any two hexagons that are left-handed trefoils realise the same knot; this one has small whole numbers as coordinates and is symmetric. -/
def hexagonalTrefoil : Fin 6 → EuclideanSpace ℝ (Fin 3) :=
  ![!₂[0, 1, -2], !₂[0, -1, 1], !₂[-2, 0, 1], !₂[1, 0, -1], !₂[1, -2, 0], !₂[-1, 1, 0]]

end Published2
