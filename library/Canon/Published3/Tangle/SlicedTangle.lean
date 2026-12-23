/-
Sliced diagrams of coloured, directed, framed tangles with coupons.
-/
import Canon.Published3.Tangle.ElementaryTangle

/-!
# Sliced diagrams of coloured tangles with coupons

A diagram of a framed tangle with coloured and directed strands, in which coupons may occur, is
drawn so that no two of its crossings, turning points and coupons lie at the same height.
Horizontal lines cut it into simple tangles: one elementary tangle between vertical strands.  A
sliced diagram is the sequence of these simple tangles, read from the bottom to the top.  The
framing is that of the plane.

The coupons come from a given family: a type `K` with the rows `bot k` and `top k` of the ends
below and above the coupon `k`.  The words of simple tangles are those of the layered diagrams
`Diagram.Layered`, with ends for labels, so that the moves `Diagram.Layered.Move` of regular
isotopy apply to sliced diagrams.

## Main definitions

* `ElementaryTangle.bottom`, `ElementaryTangle.top`: the ends of an elementary tangle.
* `SimpleTangle.bottom`, `SimpleTangle.top`: the ends of a simple tangle.
* `Published3.SlicedTangle`: the sliced diagrams from a row of ends to a row of ends.
-/

universe u v

namespace Published3

open Diagram.Layered

variable {I : Type u} {K : Type v}

/-- The end with the same colour and the other direction. -/
def TangleEnd.flip (e : TangleEnd I) : TangleEnd I :=
  (e.1, !e.2)

/-- The ends below an elementary tangle, from left to right: the two ends of a crossing, the two
ends of a cap, none for a cup, and those of `bot k` for the coupon `k`.

See more: gpt-modified-6j-symbols p.4 -/
def ElementaryTangle.bottom (bot : K → List (TangleEnd I)) (g : ElementaryTangle I K) :
    List (TangleEnd I) :=
  Piece.dom TangleEnd.flip bot g

/-- The ends above an elementary tangle, from left to right: the two ends of a crossing, which have
exchanged their places, none for a cap, the two ends of a cup, and those of `top k` for the coupon
`k`.

See more: gpt-modified-6j-symbols p.4 -/
def ElementaryTangle.top (top : K → List (TangleEnd I)) (g : ElementaryTangle I K) :
    List (TangleEnd I) :=
  Piece.cod TangleEnd.flip top g

/-- A simple tangle `(p, g, q)`: the elementary tangle `g` with the vertical strands `p` on its left
and the vertical strands `q` on its right. -/
abbrev SimpleTangle (I : Type u) (K : Type v) : Type (max u v) :=
  Layer (TangleEnd I) K

/-- The ends below a simple tangle, from left to right: the strands on the left, the ends below the
elementary tangle and the strands on the right.

See more: gpt-modified-6j-symbols p.4 -/
def SimpleTangle.bottom (bot : K → List (TangleEnd I)) (l : SimpleTangle I K) :
    List (TangleEnd I) :=
  l.1 ++ ElementaryTangle.bottom bot l.2.1 ++ l.2.2

/-- The ends above a simple tangle, from left to right: the strands on the left, the ends above the
elementary tangle and the strands on the right.

See more: gpt-modified-6j-symbols p.4 -/
def SimpleTangle.top (top : K → List (TangleEnd I)) (l : SimpleTangle I K) :
    List (TangleEnd I) :=
  l.1 ++ ElementaryTangle.top top l.2.1 ++ l.2.2

/-- A sliced diagram of a coloured, directed, framed tangle with coupons, from the row of ends `s`
below to the row of ends `t` above: a sequence of simple tangles, read from the bottom to the top,
in which the ends below the first one are `s`, the ends above each one are the ends below the next
one, and the ends above the last one are `t`.

See more: webster-knot-invariants-higher-rep p.83
See more: cdm-vassiliev-book p.31
Convention: coupons are allowed besides the crossings, cups and caps of the source, and colours form any type; without coupons these are the source's diagrams. -/
def SlicedTangle (bot top : K → List (TangleEnd I)) (s t : List (TangleEnd I)) :
    Type (max u v) :=
  {w : List (SimpleTangle I K) // IsPath TangleEnd.flip bot top s w t}

end Published3
