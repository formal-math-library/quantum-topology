import Canon.Diagram.Basic

/-!
# The diagram of the figure-eight knot

The figure-eight knot `4₁` is the only prime knot with crossing number four. Its standard diagram has
four crossings, and over- and undercrossings alternate along the knot.

## Main definitions

* `Published.KnotDiagram.figureEight`: the standard diagram of the figure-eight knot.

## See more

* D. Rolfsen, *Knots and Links* (1976), knot `4₁` of the table
-/

namespace Published.KnotDiagram

/-- The standard diagram of the figure-eight knot `4₁`, which has four crossings. Its planar diagram
notation is `X[4,2,5,1] X[8,6,1,5] X[6,3,7,4] X[2,7,3,8]`: the eight arcs are numbered along the knot,
and the symbol of a crossing lists the numbers of the four arcs that meet there, counterclockwise from
the arc on which the lower strand arrives. In the code below the places of a symbol are the darts `0`,
`1`, `2`, `3` of its crossing, so that the darts `1` and `3` lie on the upper strand, and `edge` joins
the two places where a number occurs.

See more: purcell-hyperbolic-knot-theory p.32
See more: standard textbooks -/
def figureEight : Diagram.PD where
  numCrossings := 4
  edge
    | (0, 0) => (2, 3)
    | (0, 1) => (3, 0)
    | (0, 2) => (1, 3)
    | (0, 3) => (1, 2)
    | (1, 0) => (3, 3)
    | (1, 1) => (2, 0)
    | (1, 2) => (0, 3)
    | (1, 3) => (0, 2)
    | (2, 0) => (1, 1)
    | (2, 1) => (3, 2)
    | (2, 2) => (3, 1)
    | (2, 3) => (0, 0)
    | (3, 0) => (0, 1)
    | (3, 1) => (2, 2)
    | (3, 2) => (2, 1)
    | (3, 3) => (1, 0)
  isOver d := d.2 = 1 ∨ d.2 = 3
  loops := 0
  planar := ⟨by decide⟩

end Published.KnotDiagram
