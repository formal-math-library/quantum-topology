/-
The matching condition for integers at the corners of a triangulated surface.
-/
import Canon.Published2.TriangleGluing.Basic

/-!
# The matching condition for corner coordinates

A normal curve on a triangulated surface meets each triangle in arcs that cut off one of its
corners. Conversely, numbers of arcs at the corners are those of a normal curve exactly when the two
triangles at each edge count the same number of crossings with it.

## Main definitions

* `Published3.NormalArcs.IsMatchingAt`: the matching condition at an edge.
-/

namespace Published3.NormalArcs

open Published2

variable {τ : Type*}

/-- The **matching condition** at an edge of a triangulated surface, for a tuple of integers, one
for each corner of each triangle: the integers at the two corners adjacent to the edge have the same
sum in both triangles that meet there.

Here `w (t, a)` is the integer at the corner of the triangle `t` at its vertex `a`. The edge is
given by one of the two sides of triangles that are glued to it, `s`, which lies opposite the vertex
`s.2`, so that the corners adjacent to it are those at the vertices `s.2 + 1` and `s.2 + 2`.

See more: moon-wong-roger-yang-skein p.15
Convention: the punctures of the source's surface are the vertices here. -/
def IsMatchingAt (g : TriangleGluing τ) (w : τ × Fin 3 → ℤ) (s : τ × Fin 3) : Prop :=
  w (s.1, s.2 + 1) + w (s.1, s.2 + 2) =
    w ((g.partner s).1, (g.partner s).2 + 1) + w ((g.partner s).1, (g.partner s).2 + 2)

end Published3.NormalArcs
