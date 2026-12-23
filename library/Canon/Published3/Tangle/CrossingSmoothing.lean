/-
The two smoothings of a crossing, as sliced diagrams with four ends.
-/
import Canon.Published3.Tangle.NestedArcs

/-!
# The smoothings of a crossing

A crossing of a diagram has four ends on the circle around it.  Its two smoothings join these ends
in pairs by two arcs that do not cross.  When the four ends are pulled up to one horizontal line,
either smoothing consists of two cups: in one of them the cups are nested, in the other they stand
side by side.

## Main definitions

* `SlicedTangle.smoothingEnds`: the row of the four ends.
* `SlicedTangle.crossingSmoothing`: the two smoothings.
-/

universe u v

namespace Published3.SlicedTangle

variable {I : Type u} {K : Type v} {bot top : K → List (TangleEnd I)}

/-- The four ends of a smoothed crossing, from left to right, when `x` and `y` are the left ends of
its two arcs: the arcs are nested when `b` is `false` and side by side when `b` is `true`. -/
def smoothingEnds (b : Bool) (x y : TangleEnd I) : List (TangleEnd I) :=
  if b then [x, x.flip, y, y.flip] else [x, y, y.flip, x.flip]

/-- The two **smoothings of a crossing**, drawn below a horizontal line on which the four ends of
the crossing stand in clockwise order, the first one being an end of the strand that passes under.
The `A`-smoothing, for `b = false`, joins the two outer ends and the two inner ends, by nested cups.
The `B`-smoothing, for `b = true`, joins the first two ends and the last two ends, by cups side by
side.  The arcs have any colours and directions; `x` and `y` are their left ends.

See more: standard textbooks
See more: kalfagianni-tran-knot-cabling p.14
Convention: `false` stands for the A-smoothing and `true` for the B-smoothing, as in the states `Diagram.PD.State`; the source smooths diagrams without colours and directions. -/
def crossingSmoothing (b : Bool) (x y : TangleEnd I) :
    SlicedTangle bot top [] (smoothingEnds b x y) :=
  match b with
  | false => nestedCups [x, y]
  | true => (nestedCups [x]).tensor (nestedCups [y])

end Published3.SlicedTangle
