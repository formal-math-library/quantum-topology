/-
The vertical projection of a polygonal link: regularity, over and under, signs of the crossings.
-/
import Canon.Diagram.Polygonal

/-!
# Projections of polygonal links

A polygonal link in `ℝ³` is given by listing the vertices of its polygons in order.  The lists are
a family `v j : Fin (m j + 1) → ℝ³`, one list for each `j : Fin k`; the edge `⟨j, i⟩` leads from the
vertex `v j i` to the vertex `v j (i + 1)`, and the last edge of a polygon leads back to its first
vertex.  Seen from above, the polygons draw a picture in the plane of the first two coordinates,
where the shadows of the edges may cross.

## Main definitions

* `Published3.PolygonLink.IsRegular v`: the projection of the polygons is regular.
* `Published3.PolygonLink.InGeneralPosition v e f`: the shadows of the edges `e` and `f` meet in no
  other way than a regular projection allows.
* `Published3.PolygonLink.PassesOver v e f`: the edge `e` passes over the edge `f`.
* `Published3.PolygonLink.crossingSign v e f`: the sign of the crossing at which the edge `e` passes
  over the edge `f`.
-/

namespace Published3.PolygonLink

variable {k : ℕ} {m : Fin k → ℕ} (v : (j : Fin k) → Fin (m j + 1) → EuclideanSpace ℝ (Fin 3))

/-- The places of the polygons that lie over the point `x` of the plane.  A place is a pair `(e, s)`
of an edge and a number `0 ≤ s < 1`, the position on the edge; a vertex is the place `s = 0` of the
edge that leaves it. -/
def placesOver (x : ℝ × ℝ) : Set ((Σ j : Fin k, Fin (m j + 1)) × ℝ) :=
  {p | p.2 ∈ Set.Ico (0 : ℝ) 1 ∧ Diagram.polygonShadow (Diagram.polygonPoint v p) = x}

/-- The polygons with vertex lists `v` have a *regular projection* to the plane of the first two
coordinates: the projection has only finitely many multiple points, and each of them is a double
point at which two edges cross transversely.  So exactly two places lie over such a point, they are
no vertices, and the shadows of their two edges are not parallel.

See more: hass-lagarias-pippenger-complexity p.7
See more: hass-lagarias-pippenger-complexity p.8
Convention: the projection is along the third coordinate; at a double point neither edge ends, so no vertex lies over or under another point of the polygons; places are counted, so a point at which the polygons themselves meet counts as a multiple point. -/
def IsRegular : Prop :=
  {x | (placesOver v x).Nontrivial}.Finite ∧
    ∀ x, (placesOver v x).Nontrivial → ∃ p q, placesOver v x = {p, q} ∧ p.2 ≠ 0 ∧ q.2 ≠ 0 ∧
      Diagram.polygonTurn v p.1 q.1 ≠ 0

/-- The shadows of two different edges `e` and `f` of the polygons are *in general position*: a
common point of the two closed segments is a crossing, inside both of them and with different
directions, or it is the common end of the two edges, one of which follows the other on its polygon.

See more: standard textbooks -/
def InGeneralPosition (e f : Σ j : Fin k, Fin (m j + 1)) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    Diagram.polygonShadow (Diagram.polygonPoint v (e, s)) =
        Diagram.polygonShadow (Diagram.polygonPoint v (f, t)) →
      (s ∈ Set.Ioo (0 : ℝ) 1 ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧ Diagram.polygonTurn v e f ≠ 0) ∨
        (s = 1 ∧ t = 0 ∧ f = ⟨e.1, e.2 + 1⟩) ∨ (s = 0 ∧ t = 1 ∧ e = ⟨f.1, f.2 + 1⟩)

/-- The edge `e` of the polygons *passes over* the edge `f`: the shadows of the two edges cross, at
an inner point of both, and there the point of `e` is higher than the point of `f`.

See more: hass-lagarias-pippenger-complexity p.3
Convention: the height is the third coordinate, and the link is seen from above. -/
def PassesOver (e f : Σ j : Fin k, Fin (m j + 1)) : Prop :=
  Diagram.polygonTurn v e f ≠ 0 ∧ ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1,
    Diagram.polygonShadow (Diagram.polygonPoint v (e, s)) =
        Diagram.polygonShadow (Diagram.polygonPoint v (f, t)) ∧
      Diagram.polygonPoint v (f, t) 2 < Diagram.polygonPoint v (e, s) 2

open Classical in
/-- The sign of the crossing at which the edge `e` of the polygons passes over the edge `f`: it is
`1` if the directions of `e` and `f`, in this order, are a positive basis of the plane, and `-1` if
they are a negative one. The value is `0` if `e` does not pass over `f`.

See more: cdm-vassiliev-book p.22
See more: standard textbooks
Convention: an edge is directed from its vertex to the next one of the list; the basis `(1, 0)`, `(0, 1)` of the plane is positive; the value `0` is for edges without such a crossing, where the source has no sign. -/
noncomputable def crossingSign (e f : Σ j : Fin k, Fin (m j + 1)) : ℤ :=
  if PassesOver v e f then SignType.sign (Diagram.polygonTurn v e f) else 0

end Published3.PolygonLink
