import Canon.Diagram.PlaneMoves

/-!
# Curls in plane diagrams

The first Reidemeister move puts a curl into a strand of a link diagram, or takes one out.  Here it
is read in the first of these directions.  On a strand with a direction there are four kinds of
curls: the loop turns one way or the other, and its crossing is positive or negative.

## Main definitions

* `Published2.PlaneCurl.Adds D D' i a b s t`: the diagram `D'` is `D` with a curl added on the arc
  `[a, b]` of the `i`-th curve.
* `Published2.PlaneCurl.AddsOfKind ccw positive D D'`: the diagram `D'` is `D` with a curl of the
  given kind added.
-/

namespace Published2.PlaneCurl

open Diagram PlaneDiagram

variable {n : ℕ}

/-- The diagram `D'` is the diagram `D` with a **curl** added on the arc `[a, b]` of its `i`-th
curve: a closed round disc contains this arc of both diagrams, with only the end points on the
boundary circle, and nothing else of them; the two diagrams agree outside the arc; and the arc of
`D` does not cross itself, while the arc of `D'` crosses itself exactly once, at the parameters
`s < t`.

See more: cdm-vassiliev-book p.21
See more: goussarov-polyak-viro-virtual p.3
See more: coward-lackenby-upper-bound p.1 -/
def Adds (D D' : PlaneDiagram n) (i : Fin n) (a b s t : ℝ) : Prop :=
  ∃ c r, AddsKink D D' c r i a b s t

/-- The diagram `D'` is the diagram `D` with a **curl of a given kind** added: from the new crossing
back to it the strand turns counterclockwise exactly if `ccw` is true, and the crossing is positive
exactly if `positive` is true.

When the loop turns counterclockwise, the strand comes back to the crossing pointing to the right of
the direction in which it left.

See more: cdm-vassiliev-book p.21
See more: goussarov-polyak-viro-virtual p.3
See more: coward-lackenby-upper-bound p.1
Convention: the curves of a diagram are directed by their parametrization; the sign of a crossing is its local writhe. -/
def AddsOfKind (ccw positive : Bool) (D D' : PlaneDiagram n) : Prop :=
  ∃ i a b s t, Adds D D' i a b s t ∧
    (ccw = true ↔ planeDet (deriv (D' i) s) (deriv (D' i) t) < 0) ∧
    (positive = true ↔ D'.localWrithe (D' i s) = 1)

end Published2.PlaneCurl
