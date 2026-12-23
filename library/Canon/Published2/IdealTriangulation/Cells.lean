/-
The open cells of an ideal triangulation: open faces, open edges, the 1-skeleton and the open star
of an edge.
-/
import Canon.Lemmas.Surface.PuncturedTriangulation

/-!
# The open cells of an ideal triangulation

An ideal triangulation of a surface `S` with a set `P` of marked points (punctures) presents `S` as
a union of triangles whose corners are the marked points.  Triangles may share several sides, and
two sides of one triangle may be glued to each other.  The interiors of the triangles and of their
sides are embedded in `S`: with the marked points they divide `S` into open cells.

## Main definitions

* `Published2.IdealTriangulation.openFace T f`: the open face of the triangle `f`.
* `Published2.IdealTriangulation.openEdge T e`: the edge `e` without its ends.
* `Published2.IdealTriangulation.skeleton T`: the 1-skeleton.
* `Published2.IdealTriangulation.edgeStar T e`: the open star of the edge `e`.
-/

open Surface

namespace Published2.IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {P : Set S} {F E : Type*}
  (T : PuncturedIdealTriangulation S P F E)

/-- The **open face** `f` of an ideal triangulation: the image in the surface of the interior of
the triangle `f`, the points all of whose barycentric coordinates are positive.

See more: le-yu-quantum-traces-sl p.64
See more: bonahon-wong-quantum-traces p.4
See more: le-quantum-teichmuller-trace-map p.8
See more: standard textbooks -/
def openFace (f : F) : Set S :=
  T.faceMap f '' {x | ∀ i, 0 < x i}

/-- The **open edge** `e` of an ideal triangulation: the edge without its ends, the image in the
surface of the interior of any side labelled `e`.  The interior of the side `k` of a triangle
consists of the points whose only vanishing coordinate is the one of the opposite corner `k + 2`.

See more: le-yu-quantum-traces-sl p.64
See more: bonahon-wong-quantum-traces p.4
See more: le-quantum-teichmuller-trace-map p.8
See more: standard textbooks -/
def openEdge (e : E) : Set S :=
  {s | ∃ f k, T.side f k = e ∧ ∃ x, (∀ i, x i = 0 ↔ i = k + 2) ∧ T.faceMap f x = s}

/-- The **1-skeleton** of an ideal triangulation: the union of its vertices, which are the marked
points, and of its edges.

Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.19.
See more: Miller, Lectures on Algebraic Topology, Definition 14.5
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.15.
See more: Miller, Lectures on Algebraic Topology, Definition 14.5
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.16.
See more: Miller, Lectures on Algebraic Topology, Definition 14.5 -/
def skeleton : Set S :=
  P ∪ ⋃ e, openEdge T e

/-- The **open star** of the edge `e` of an ideal triangulation: the union of the interiors of the
edge itself and of the triangles that have it as a side.

See more: standard textbooks -/
def edgeStar (e : E) : Set S :=
  openEdge T e ∪ ⋃ (f : F) (_ : ∃ k, T.side f k = e), openFace T f

end Published2.IdealTriangulation
