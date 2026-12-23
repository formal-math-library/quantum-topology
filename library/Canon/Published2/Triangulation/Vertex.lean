/-
The vertices of a surface glued from triangles, and the turning of the corners about them.
-/
import Canon.Lemmas.Links2.Triangulation.DualPairing
import Canon.Skein.Teichmuller.Quantum.ChekhovFock

/-!
# The vertices of a triangulated surface

A combinatorial triangulation consists of triangles whose sides are glued in pairs, some sides
perhaps staying free; the sides `0, 1, 2` of every triangle are listed counterclockwise.  A corner
of a triangle is named by the side that begins there, counterclockwise around the triangle: the
corner `(f, i)` is the end of the side `i - 1` and the beginning of the side `i` of `f`.

## Main definitions

* `Published2.Triangulation.Vertex Δ`, `Published2.Triangulation.vertex Δ`: the vertices of the
  surface, and the vertex at which a corner lies.
* `Published2.Triangulation.turn Δ`: the permutation of the corners that turns a corner about its
  vertex.
-/

noncomputable section

namespace Published2.Triangulation

variable (Δ : CombinatorialTriangulation)

/-- The *vertices* of the surface glued from the triangles of `Δ`: the classes of corners of
triangles that are brought together when the sides are glued.  When two sides are glued, the
beginning of each is brought together with the end of the other.

See more: korinman-stated-skein-survey p.3
Convention: the sides of every triangle are listed counterclockwise and glued with reversed directions, so the surface is oriented; the vertices are the punctures of the ideal triangulation, on the boundary too. -/
abbrev Vertex : Type := Δ.Vertex

/-- The vertex of the surface at which a corner of a triangle lies.

See more: korinman-stated-skein-survey p.3
Convention: the corner `(f, i)` is the one at which the side `i` of the triangle `f` begins, going counterclockwise around `f`. -/
abbrev vertex (p : Δ.Face × Fin 3) : Vertex Δ := Δ.vertex p

/-- The permutation of the corners of the triangles that *turns a corner about its vertex*: a corner
goes to the next one clockwise at the same vertex, the one on the other side of the edge that begins
there.  In a surface without boundary its cycles are the vertices.

See more: standard textbooks
Convention: the corner `(f, i)` is the one at which the side `i` of the triangle `f` begins; if this side lies on the boundary, the turn goes along it to its other end, so that the cycles are the inner vertices and the boundary components. -/
def turn : Equiv.Perm (Δ.Face × Fin 3) :=
  (dualPairing_involutive Δ).toPerm.trans Δ.dualRotation

end Published2.Triangulation
