/-
Small sliced diagrams: circles, curls, the Hopf link and trivial bottom tangles.
-/
import Canon.Published3.Tangle.BottomEnds
import Canon.Published3.Tangle.Closure

/-!
# Small sliced diagrams

The simplest sliced diagrams of coloured and directed tangles: a circle, a strand with a curl, the
circle with a curl, the Hopf link, and the trivial bottom tangles.  They contain no coupons.

## Main definitions

* `SlicedTangle.circle`: a circle without crossings.
* `SlicedTangle.curl`: a strand with one curl.
* `SlicedTangle.curledCircle`: a circle with one curl.
* `SlicedTangle.hopfLink`: the Hopf link.
* `SlicedTangle.trivialBottom`: the trivial bottom tangles.
-/

universe u v

namespace Published3

open Diagram.Layered

namespace SlicedTangle

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The diagram of one crossing: the strand with the end `a` at the lower left passes over the other
one, with the end `b` at the lower right, if `over` is true, and under it otherwise. -/
def crossing (a b : TangleEnd I) (over : Bool) : SlicedTangle bot top [a, b] [b, a] :=
  ofElementary (.cross a b over)

/-- A circle without crossings, the diagram of the unknot: a cup and a cap.  Its left side has the
colour and the direction of `a`, so it runs clockwise if `a` is directed upwards.

See more: standard textbooks -/
def circle (a : TangleEnd I) : SlicedTangle bot top [] [] :=
  rightClosure (id [a])

/-- A vertical strand with the colour and the direction of `a` that carries one **curl** on its
right side: a cup, a crossing of the strand with itself and a cap.  The crossing is positive or
negative as prescribed.  The positive curl is the diagram of the full twist of the strand.

See more: habiro-bottom-tangles p.16
See more: standard textbooks
Convention: the source has the positive full twist of any number of parallel strands; this is the case of one strand, and the same diagram with a negative crossing. -/
def curl (a : TangleEnd I) (positive : Bool) : SlicedTangle bot top [a] [a] :=
  partialRightClosure (s := [a]) (t := [a]) [a] (crossing a a positive)

/-- A circle with one curl: the closure of a strand that carries a positive or a negative curl.  It
is the diagram with one crossing of the unknot, with the framing `1` or `-1`.

See more: standard textbooks
Convention: the circle runs clockwise if `a` is directed upwards, and anticlockwise otherwise. -/
def curledCircle (a : TangleEnd I) (positive : Bool) : SlicedTangle bot top [] [] :=
  rightClosure (curl a positive)

/-- The **Hopf link** with two coloured components: the closure of two strands `a` and `b` that
cross twice, with the strand from the lower left over the other one at both crossings if `over` is
true, and under it at both crossings otherwise.  When `a` and `b` have the same direction, the
linking number is `1` in the first case and `-1` in the second.

See more: bbc-spin-modular-categories p.13
See more: ng-knot-braid-invariants p.33 -/
def hopfLink (a b : TangleEnd I) (over : Bool) : SlicedTangle bot top [] [] :=
  rightClosure ((crossing a b over).comp (crossing b a over))

/-- The trivial bottom tangle with the colours `c`: arcs without crossings side by side, one for
every pair of neighbouring ends.  For `n` components of one colour this is `η_n`.

See more: habiro-bottom-tangles p.16
Convention: diagrams are read from the bottom to the top; in the source they are read from the top to the bottom, so that a bottom tangle is there a morphism to `b ^ ⊗ n`. -/
def trivialBottom : (c : List I) → SlicedTangle bot top (bottomEnds c) []
  | [] => id []
  | i :: c => (ofElementary (.cap (i, true))).tensor (trivialBottom c)

end SlicedTangle

end Published3
