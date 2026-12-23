/-
The sliced diagram without directions that underlies a sliced diagram of a coloured tangle.
-/
import Canon.Diagram.StripTangle
import Canon.Published3.Tangle.SlicedTangle

/-!
# Forgetting the directions of a tangle

A sliced diagram of a coloured, directed tangle without coupons has an underlying diagram without
colours and directions.  It is obtained piece by piece, and lies in the official words of
`Diagram.IsSliced`.

## Main definitions

* `ElementaryTangle.forgetDirections`: for the elementary tangles.
* `SimpleTangle.forgetDirections`: for the simple tangles.
* `SlicedTangle.forgetDirections`: for the sliced diagrams.
-/

universe u v

namespace Published3

variable {I : Type u} {K : Type v} [IsEmpty K]

/-- The elementary tangle without directions that underlies a directed and coloured one, when there
are no coupons: a crossing in which the strand from the lower left passes over becomes
`crossPos`, the other crossings become `crossNeg`, and a cap becomes a maximum, a cup a minimum.

See more: cdm-vassiliev-book p.31 -/
def ElementaryTangle.forgetDirections : ElementaryTangle I K → Diagram.Elementary
  | .inl k => isEmptyElim k
  | .inr (.inl _) => .max
  | .inr (.inr (.inl _)) => .min
  | .inr (.inr (.inr (_, _, true))) => .crossPos
  | .inr (.inr (.inr (_, _, false))) => .crossNeg

/-- The simple tangle without directions that underlies a directed and coloured one: a row made of
the underlying elementary tangle and of as many vertical strands on each side of it as before.

See more: cdm-vassiliev-book p.31 -/
def SimpleTangle.forgetDirections (l : SimpleTangle I K) : List Diagram.Elementary :=
  Diagram.Sliced.pad l.1.length l.2.2.length [ElementaryTangle.forgetDirections l.2.1]

/-- The sliced diagram without directions that underlies a sliced diagram of a directed and coloured
tangle.

See more: cdm-vassiliev-book p.31
Convention: the word of the result lists its rows from the top down, the word of `T` its simple tangles from the bottom up. -/
def SlicedTangle.forgetDirections {bot top : K → List (TangleEnd I)} {s t : List (TangleEnd I)}
    (T : SlicedTangle bot top s t) : List (List Diagram.Elementary) :=
  (T.1.map SimpleTangle.forgetDirections).reverse

end Published3
