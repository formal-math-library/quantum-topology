/-
Ends of coloured tangles, and the elementary coloured tangles with coupons.
-/
import Canon.Diagram.RegularIsotopy

/-!
# Elementary coloured tangles

A framed tangle with coloured and directed strands, in which coupons may occur, is cut by
horizontal lines into elementary tangles beside vertical strands.  The strands that meet a line are
recorded by their ends, a colour and a direction; the elementary tangles are the crossings, the
cups, the caps and the coupons.  They are the pieces of the layered diagrams `Diagram.Layered`, with
ends for the labels of strands.

## Main definitions

* `Published3.TangleEnd`: the ends of strands on a horizontal line.
* `Published3.ElementaryTangle`: the elementary coloured tangles.
-/

universe u v

namespace Published3

open Diagram.Layered

/-- An end of a coloured tangle on a horizontal line: the colour of the strand that ends there, and
the direction of the strand at this point, `true` when it runs upwards and `false` when it runs
downwards.  Rows of ends, from left to right, are the objects of the category of coloured tangles.

See more: bcgp-non-semisimple-tqft p.7
See more: costantino-geer-patureau-surgery-non-semisimple p.22
Convention: the colours form any type; the sign + is `true` and stands for a strand that runs upwards. -/
abbrev TangleEnd (I : Type u) : Type u :=
  I × Bool

/-- The elementary coloured tangles, with coupons named by `K`:

* the crossings `Piece.cross a b over`: a strand with the end `a` at the lower left and a strand
  with the end `b` at the lower right exchange their places, and the first of them passes over the
  second when `over` is `true`, and under it otherwise;
* the cups `Piece.cup a`: an arc with one minimum and both ends above, the left one being `a` and
  the right one the end of the same colour and the other direction;
* the caps `Piece.cap a`: an arc with one maximum and both ends below, the right one being `a` and
  the left one the end of the same colour and the other direction;
* the coupons `Piece.node k`.

See more: garoufalidis-le-nahm-sums p.41
See more: cdm-vassiliev-book p.31
See more: bbc-spin-modular-categories p.12
Convention: the strands of a crossing may have any directions; vertical strands are no elementary tangles here, they stand beside one in a simple tangle. -/
abbrev ElementaryTangle (I : Type u) (K : Type v) : Type (max u v) :=
  Piece (TangleEnd I) K

end Published3
