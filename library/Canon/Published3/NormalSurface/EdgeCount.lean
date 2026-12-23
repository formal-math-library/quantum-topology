/-
The points of a normal surface on the edges of the tetrahedra.
-/
import Canon.Published3.NormalSurface.PieceCoordinates

/-!
# The points of a normal surface on an edge

## Main definitions

* `Published3.NormalSurface.edgeCount`: the number of points in which a normal surface or an
  octagonal almost normal surface meets an edge of a tetrahedron.
-/

namespace Published3.NormalSurface

open TuraevViro

/-- The **number of points on an edge**: the points in which the surface with the coordinates `x`
meets the edge `s` of the tetrahedron `t`.  A triangle or a square meets an edge in at most one
point, and an octagon meets two of the six edges twice and the others once.  For the coordinates of
a single disc this is the number of times that the disc meets the edge.

See more: hass-lagarias-pippenger-complexity p.23
See more: schleimer-sphere-recognition-lies p.7
Convention: the coordinates are those of `Published3.NormalSurface.arcCount`; they may lie in any additive monoid. -/
def edgeCount {τ R : Type*} [AddCommMonoid R] (x : τ × Fin 10 → R) (t : τ)
    (s : TetrahedronEdge) : R :=
  ∑ k, edgePoints k s • x (t, k)

end Published3.NormalSurface
