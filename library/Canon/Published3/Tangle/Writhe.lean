/-
Signs of crossings, writhe and self-writhes of sliced diagrams of coloured tangles.
-/
import Canon.Published3.Tangle.SlicedTangle
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Writhe and self-writhes of sliced diagrams

A crossing of two directed strands is positive or negative.  The writhe of a diagram is the sum of
the signs of its crossings, and the self-writhe of a component is the sum of the signs of the
crossings of this component with itself.  In a sliced diagram the components are told apart by
their colours.

## Main definitions

* `ElementaryTangle.sign`: the sign of a crossing.
* `SlicedTangle.writhe`: the writhe of a sliced diagram.
* `SlicedTangle.selfWrithe`: the self-writhe of the component with a given colour.
-/

universe u v

namespace Published3

variable {I : Type u} {K : Type v}

/-- The sign, or local writhe, of a crossing in a sliced diagram: `1` at a positive crossing, where
the strand that passes under runs to the left as seen along the strand that passes over, and `-1`
at a negative one.  When both strands run upwards, the crossing is positive if the strand from the
lower left passes over.

See more: cdm-vassiliev-book p.22
Convention: the value is `0` at the cups, the caps and the coupons, which contain no crossing. -/
def ElementaryTangle.sign : ElementaryTangle I K → ℤ
  | .inr (.inr (.inr (a, b, over))) => (if over then 1 else -1) * if a.2 = b.2 then 1 else -1
  | _ => 0

/-- What an elementary tangle adds to the self-writhe of the component with the colour `k`: its sign
when it is a crossing of two strands of this colour, and `0` otherwise. -/
def ElementaryTangle.selfSign [DecidableEq I] (k : I) (g : ElementaryTangle I K) : ℤ :=
  match g with
  | .inr (.inr (.inr (a, b, _))) => if a.1 = k ∧ b.1 = k then sign g else 0
  | _ => 0

namespace SlicedTangle

variable {bot top : K → List (TangleEnd I)} {s t : List (TangleEnd I)}

/-- The writhe, or total writhe, of a sliced diagram: the sum of the signs of its crossings.

See more: cdm-vassiliev-book p.22 -/
def writhe (T : SlicedTangle bot top s t) : ℤ :=
  (T.1.map fun l => ElementaryTangle.sign l.2.1).sum

/-- The self-writhe of the component with the colour `k` of a sliced diagram: the sum of the signs
of the crossings at which both strands belong to this component.

See more: maulik-stable-pairs-homfly p.14
See more: garoufalidis-jones-slopes p.3
See more: murakami-murakami-colored-jones-volume p.1
Convention: the components of the diagram are told apart by their colours; if several components have the colour `k`, all crossings among them are counted. -/
def selfWrithe [DecidableEq I] (T : SlicedTangle bot top s t) (k : I) : ℤ :=
  (T.1.map fun l => ElementaryTangle.selfSign k l.2.1).sum

end SlicedTangle

end Published3
