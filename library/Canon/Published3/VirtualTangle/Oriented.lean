/-
Oriented virtual tangle diagrams.
-/
import Canon.Published3.VirtualTangle.Diagram

/-!
# Oriented virtual tangle diagrams

An oriented virtual tangle diagram is a virtual tangle diagram whose strands are directed.  At the
ends on the boundary of the disk the strands come in or go out, and every crossing is positive or
negative.

## Main definitions

* `Published3.OrientedVirtualTangleDiagram k`: the oriented virtual tangle diagrams with `k` ends.
* `Published3.OrientedVirtualTangleDiagram.sign`: the sign of a crossing.
* `Published3.OrientedVirtualTangleDiagram.IsIso`: two records of one diagram.
-/

namespace Published3

open BarNatan

/-- An **oriented virtual tangle diagram** with `k` ends: a virtual tangle diagram together with the
directions of its strands.  They are recorded at the ends of the arcs, which are the ends of the
diagram and the darts of its crossings: `start x` tells whether the strand is directed away from
`x`, that is, whether it enters the disk at the end `x` or leaves the crossing at the dart `x`.  An
arc runs from one of its two ends to the other, and a strand that arrives at a crossing leaves it at
the opposite dart.  The direction of a closed curve without crossings is not recorded: rerouting
such a curve through virtual crossings can reverse it.

See more: standard textbooks
Convention: the combinatorial form, without virtual crossings; `start x` holds iff the strand enters the disk at the end `x`, or leaves the crossing at the dart `x`; closed curves without crossings carry no direction, since rerouting them can reverse it. -/
structure OrientedVirtualTangleDiagram (k : ℕ) extends VirtualTangleDiagram k where
  /-- Whether the strand is directed away from this end of an arc. -/
  start : ArcEnd (Fin numCrossings) (fun _ => 4) k → Bool
  /-- An arc starts at exactly one of its two ends. -/
  start_pair : ∀ x, start (arcs.pair x) = !start x
  /-- A strand leaves a crossing opposite to where it arrives. -/
  start_opp : ∀ (c : Fin numCrossings) (p : Fin 4),
    start (Sum.inr ⟨c, p + 2⟩) = !start (Sum.inr ⟨c, p⟩)

namespace OrientedVirtualTangleDiagram

variable {k : ℕ}

/-- The sign of a crossing of an oriented virtual tangle diagram: `1` at a positive crossing, where
a counterclockwise quarter turn takes the direction of the over strand to that of the under strand,
and `-1` at a negative crossing.

See more: standard textbooks -/
def sign (D : OrientedVirtualTangleDiagram k) (c : Fin D.numCrossings) : ℤ :=
  if (D.start (Sum.inr ⟨c, 0⟩) == D.start (Sum.inr ⟨c, 1⟩)) != D.oddOver c then 1 else -1

/-- Two records of one oriented virtual tangle diagram: they have equally many closed curves without
crossings, and they differ by a renumbering `e` of the crossings together with a rotation `r c` of
the numbering of the four darts at each crossing `c`, which carry arcs to arcs, over strands to over
strands and directions to directions.  The ends keep their numbers.

See more: standard textbooks
Convention: the ends on the boundary are fixed, and the crossings are matched by a bijection that keeps the counterclockwise order of the darts, the over strands and the directions. -/
def IsIso (D D' : OrientedVirtualTangleDiagram k) : Prop :=
  D.arcs.loops = D'.arcs.loops ∧
    ∃ (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Fin 4),
      (∀ x, D'.arcs.pair (TangleDiagram.relabel e r x) =
        TangleDiagram.relabel e r (D.arcs.pair x)) ∧
      (∀ c, D'.oddOver (e c) = (D.oddOver c != decide (r c = 1 ∨ r c = 3))) ∧
      ∀ x, D'.start (TangleDiagram.relabel e r x) = D.start x

/-- Whether two records are records of one diagram can be decided: there are finitely many ways to
match the crossings and to turn their darts. -/
instance IsIso.instDecidable (D D' : OrientedVirtualTangleDiagram k) : Decidable (IsIso D D') :=
  inferInstanceAs (Decidable (_ ∧ _))

end OrientedVirtualTangleDiagram

end Published3
