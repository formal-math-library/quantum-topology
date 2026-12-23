/-
Abstract link diagrams: decorated graphs of valence four with a cyclic order at each vertex.
-/
import Mathlib.Data.ZMod.Defs

/-!
# Abstract link diagrams

A virtual link has a diagram on a closed oriented surface instead of the plane.  What matters of
the surface is a neighbourhood of the curves: a disc around each crossing, a band along each arc
from one crossing to the next, and an annulus around each curve that meets no crossing.  A diagram
on such a surface of discs and bands is an abstract link diagram.  It is determined by its graph,
the cyclic order of the four ends of arcs at each crossing, and the choice of the over strand
there.

The diagrams of classical links are the abstract link diagrams whose surface embeds in the sphere;
for them the library has the codes `Diagram.PD`.

## Main definitions

* `Published3.AbstractLinkDiagram`: an abstract link diagram.
* `Published3.OrientedAbstractLinkDiagram`: an abstract link diagram with directed curves.
* `Published3.OrientedAbstractLinkDiagram.circles`: the diagram of `n` curves without crossings.
-/

namespace Published3

/-- An **abstract link diagram**, or decorated graph of a virtual link: a finite graph in which
four ends of arcs meet at each crossing, in a given cyclic order, two opposite ones belonging to
the over strand and the other two to the under strand, together with a number of closed curves
that meet no crossing.

The pairs `(c, 0)`, `(c, 1)`, `(c, 2)`, `(c, 3)` are the ends of arcs at the crossing `c`, in their
cyclic order, counterclockwise for the orientation of the surface.  Every arc has two ends, which
`edge` exchanges.  The label `isOver` tells whether an end belongs to the over strand of its
crossing; the labels alternate around the crossing, so that opposite ends lie on one strand.  No
planarity is asked for, and the diagram may be empty.

See more: kuperberg-what-is-a-virtual-link p.1
See more: carter-kamada-saito-stable-equivalence p.3
Convention: the diagram is given by its code, that is up to homeomorphism of the surface of discs and bands, with numbered crossings and with the ends at each crossing numbered in their cyclic order; closed curves without crossings are allowed and counted. -/
structure AbstractLinkDiagram where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The other end of the arc with the given end. -/
  edge : Fin numCrossings × ZMod 4 → Fin numCrossings × ZMod 4
  /-- The other end of an arc, seen from its second end, is its first end. -/
  edge_edge : ∀ d, edge (edge d) = d := by decide
  /-- The two ends of an arc are different. -/
  edge_ne : ∀ d, edge d ≠ d := by decide
  /-- Whether an end belongs to the over strand of its crossing. -/
  isOver : Fin numCrossings × ZMod 4 → Bool
  /-- Over and under alternate around a crossing. -/
  isOver_add_one : ∀ c i, isOver (c, i + 1) = !isOver (c, i) := by decide
  /-- The number of closed curves that meet no crossing. -/
  loops : ℕ

/-- An **oriented abstract link diagram**: an abstract link diagram with a direction on each of its
curves.  An arc runs from one of its ends to the other, and a strand that arrives at a crossing
leaves it at the opposite end.  The direction of a closed curve without crossings is not recorded,
since a half turn of the annulus around the curve reverses it.

See more: boden-karimi-classical-results-alternating p.3
See more: kuperberg-what-is-a-virtual-link p.5
Convention: `out d` is true when the curve leaves the crossing at the end `d` and false when it arrives there; a closed curve without crossings needs no mark, since its two directions differ by a homeomorphism of the annulus around it. -/
structure OrientedAbstractLinkDiagram extends AbstractLinkDiagram where
  /-- Whether the curve leaves its crossing at the given end. -/
  out : Fin numCrossings × ZMod 4 → Bool
  /-- An arc leaves exactly one of its two ends. -/
  out_edge : ∀ d, out (edge d) = !out d := by decide
  /-- A strand leaves a crossing opposite to the end at which it arrives. -/
  out_add_two : ∀ c i, out (c, i + 2) = !out (c, i) := by decide

namespace OrientedAbstractLinkDiagram

/-- The diagram of `n` disjoint circles without any crossing, the standard diagram of the unlink
with `n` components.

See more: carter-kamada-saito-stable-equivalence p.8
Convention: the trivial diagram lies on `n` annuli, one around each circle; `n = 0` gives the empty diagram. -/
def circles (n : ℕ) : OrientedAbstractLinkDiagram where
  numCrossings := 0
  edge := id
  edge_edge _ := rfl
  edge_ne d := d.1.elim0
  isOver _ := true
  isOver_add_one c := c.elim0
  loops := n
  out _ := true
  out_edge d := d.1.elim0
  out_add_two c := c.elim0

end OrientedAbstractLinkDiagram

end Published3
