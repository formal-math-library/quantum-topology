/-
The identity, the cup and the cap among the Temperley–Lieb diagrams, and the circles that are formed
when diagrams are glued.
-/
import Canon.TemperleyLieb.Encircle
import Canon.TemperleyLieb.MarkovTrace

/-!
# Elementary planar diagrams and circles

## Main definitions

* `Published2.PlanarDiagram.identity n`, `Published2.PlanarDiagram.cup`,
  `Published2.PlanarDiagram.cap`: the diagram of `n` vertical strands and the two diagrams with a
  single arc and both ends on one edge.
* `Published2.PlanarDiagram.circles a b`: the number of circles formed when `b` is placed above `a`.
* `Published2.PlanarDiagram.traceCircles a`: the number of circles of the trace closure of `a`.
* `Published2.PlanarDiagram.meanderCircles a b`: the number of circles formed by `a` and the mirror
  image of `b`, glued along the whole boundary.
-/

namespace Published2.PlanarDiagram

open TemperleyLiebB

variable {l m n p : ℕ}

/-- The **identity diagram** of `n` points: `n` vertical segments, the `i`-th of which runs from the
`i`-th point of the bottom edge to the `i`-th point of the top edge.

See more: khovanov-functor-valued-tangles p.11
Convention: the source has an even number of points on each edge, here any number is allowed. -/
def identity (n : ℕ) : Diagram n n :=
  Diagram.id n

/-- The **cup**: no point on the bottom edge and two points on the top edge, which an arc joins.

See more: gjs-finiteness-skein-modules p.17
Convention: diagrams are read from the bottom edge to the top edge, so that the cup is a morphism from `0` to `2`. -/
def cup : Diagram 0 2 :=
  Diagram.arcUp

/-- The **cap**: two points on the bottom edge, which an arc joins, and no point on the top edge.

See more: gjs-finiteness-skein-modules p.17
Convention: diagrams are read from the bottom edge to the top edge, so that the cap is a morphism from `2` to `0`. -/
def cap : Diagram 2 0 :=
  Diagram.arcDown

/-- The number of **circles of a composite**: the closed curves that are formed when the diagram `b`
is placed above the diagram `a` and the points on the common edge are glued. In the composite of `a`
and `b` in the Temperley–Lieb category each of them is removed and replaced by a factor.

See more: khovanov-functor-valued-tangles p.12
Convention: the source has an even number of points on each edge, here any number is allowed. -/
def circles (a : Diagram l m) (b : Diagram m p) : ℕ :=
  a.loops b

/-- The number of circles of the **trace closure** of a diagram with as many points on the bottom
edge as on the top edge: every point of the top edge is led around the diagram, without crossings,
to the point of the bottom edge below it.

See more: aharonov-jones-landau p.9 -/
def traceCircles (a : Diagram n n) : ℕ :=
  a.closureLoops

/-- The number of circles that two diagrams `a` and `b` on the same boundary points form together,
when the mirror image of `b` is glued to `a` along all of the boundary: first along the top edge of
`a`, then the two edges that are left, as in the trace closure. When all points are on the top edge,
the two diagrams are crossingless matchings, and the circles form a meander.

See more: khovanov-functor-valued-tangles p.14
Convention: the source has an even number of points on the top edge and none on the bottom edge. -/
def meanderCircles (a b : Diagram m n) : ℕ :=
  circles a b.flip + traceCircles (a.comp b.flip)

end Published2.PlanarDiagram
