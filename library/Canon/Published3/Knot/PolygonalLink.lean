/-
Polygonal links of Euclidean 3-space: their smooth forms and their elementary moves.
-/
import Canon.Knot.Basic
import Canon.Lemmas.Knot.Braided
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Polygonal links: smooth forms and elementary moves

A polygonal link with `n` components in Euclidean 3-space is given by the vertices of its
components, each list to be read cyclically (`PolyLink n`); `PolyLink.Embedded` says that the
polygons are simple and disjoint.

## Main definitions

* `Published3.PolygonalLink.IsSmoothForm P L`: the smooth link `L` has the type of the polygonal
  link `P`.
* `Published3.PolygonalLink.IsElementaryMove P P'`: the polygonal links `P` and `P'` differ by one
  elementary move, in which an edge is pushed across a triangle.
-/

open scoped Manifold

namespace Published3.PolygonalLink

variable {n : ℕ}

/-- The component `i` of the polygonal link `P` as a closed curve of period `2π`. It starts at the
first vertex of the list and runs through the edges in turn, each at constant speed and all in
equal times. -/
noncomputable def curve (P : PolyLink n) (i : Fin n) : ℝ → EuclideanSpace ℝ (Fin 3) :=
  Knot.polyPath (P i).length (Knot.listCycle (P i))

/-- The smooth link `L` is a *smooth form* of the polygonal link `P`: the polygons of `P` form a
link, and every smooth link that runs close enough to them, in position and in direction, is
isotopic to `L`. Rounding the corners of `P` a little gives such links, so the smooth forms of `P`
are the links isotopic to a rounding of `P`.

See more: standard textbooks
Convention: components are numbered, and oriented by the order of their vertices; isotopy is smooth isotopy of links; a curve runs close to a polygon in direction if its velocity is positive along every vector along which the polygon advances around that time. -/
def IsSmoothForm (P : PolyLink n) (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : Prop :=
  P.Embedded ∧ Knot.NearIso (curve P) L

/-- The polygonal link `P'` arises from `P` by putting one vertex `C` between the ends of an edge
`A B`, where the triangle `A B C` meets `P` in the edge `A B` only; the lists of `P'` may start at
other vertices. -/
def AddsVertex (P P' : PolyLink n) : Prop :=
  ∃ Q : PolyLink n, P.Move Q ∧ ∀ i, (Q i).IsRotated (P' i)

/-- The polygonal links `P` and `P'` differ by one *elementary move*: an edge `A B` of one of them
is moved across a triangle `A B C`, which meets the link in this edge only, to the two other sides
`A C` and `C B`, and the result is the other link.

See more: hass-lagarias-pippenger-complexity p.2
Convention: the triangle may be flat, with `C` between `A` and `B`, so cutting an edge in two is an elementary move; components are numbered and oriented, and may start at any of their vertices. -/
def IsElementaryMove (P P' : PolyLink n) : Prop :=
  P.Embedded ∧ P'.Embedded ∧ (AddsVertex P P' ∨ AddsVertex P' P)

end Published3.PolygonalLink
