/-
The gluing scheme of an ideal triangulation: a word of three signed letters for every triangle.
-/
import Canon.Published2.PolygonalPresentation
import Canon.Surface.PuncturedTriangulation

/-!
# The gluing scheme of an ideal triangulation

An ideal triangulation presents a surface as a union of triangles, with matched sides glued
together. After a choice of a direction for every edge, the surface is described by words: going
once around a triangle counterclockwise one reads its three edges, with an exponent `-1` where the
edge runs clockwise.

## Main definitions

* `Published2.IdealTriangulation.EdgeDirection T`: directions of the edges.
* `Published2.IdealTriangulation.scheme d`: the gluing scheme, a polygonal presentation.
-/

namespace Published2.IdealTriangulation

open Surface

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}

/-- A **direction of the edges** of an ideal triangulation.  It says for every side of every
triangle whether the edge runs counterclockwise around the triangle.  The triangles are glued with
matching orientations: an edge between two sides runs counterclockwise on one of them and clockwise
on the other.

See more: standard textbooks -/
structure EdgeDirection (T : PuncturedIdealTriangulation S P F E) where
  /-- Whether the edge on the side `k` of the triangle `f` runs counterclockwise around `f`. -/
  isCounterclockwise : F → Fin 3 → Bool
  /-- An edge that lies on two sides has different directions on them. -/
  ne_of_side_eq : ∀ f k g l, (f, k) ≠ (g, l) → T.side f k = T.side g l →
    isCounterclockwise f k ≠ isCounterclockwise g l

/-- The **gluing scheme** of an ideal triangulation with directed edges: the polygonal presentation
whose polygons are the triangles and whose letters are the edges.  The word of a triangle lists the
edges on its sides in counterclockwise order; the sign of a letter is positive when the edge runs
counterclockwise around the triangle.

See more: standard textbooks
See more: fomin-shapiro-thurston-triangulated-surfaces p.7 -/
def scheme {T : PuncturedIdealTriangulation S P F E} (d : EdgeDirection T) :
    PolygonalPresentation F E where
  word f := [(T.side f 0, d.isCounterclockwise f 0), (T.side f 1, d.isCounterclockwise f 1),
    (T.side f 2, d.isCounterclockwise f 2)]
  word_ne_nil _ := List.cons_ne_nil _ _

end Published2.IdealTriangulation
