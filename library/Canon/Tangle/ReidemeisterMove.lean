import Canon.Tangle.DiagramMoves

/-!
# The Reidemeister moves of plane diagrams of links and tangles

`TangleB.IsReidemeisterMove T T'` says that the plane diagrams of the tangles `T` and `T'` differ
by one Reidemeister move: Move I (a curl is inserted or deleted, `TangleB.IsCurlMove`), Move II
(the tangency move, `TangleB.IsTangencyMove`) or Move III (the triple point move,
`TangleB.IsTriplePointMove`).  A link is a tangle without end points, so the relation covers the
plane diagrams of links and those of tangles at once.
-/

namespace TangleB

/-- The plane diagrams of `T` and `T'` differ by one Reidemeister move, a change of the diagram
inside a disc of the plane which leaves it untouched outside the disc, of one of three kinds.
Move I inserts or deletes a curl, a kink of one strand with exactly one crossing with itself,
twisted to the left or to the right.  Move II, the tangency move, pushes one of two strands which
do not meet in the disc across the other, so that they cross twice with the same strand on top at
both crossings, or undoes this.  Move III, the triple point move, slides a strand across the
crossing of two other strands, the three strands being layered as a top, a middle and a bottom
strand.

See more: goussarov-polyak-viro-virtual p.3
See more: coward-lackenby-upper-bound p.1
Convention: a diagram is recorded by a tangle in generic position in its box of width `w` and height `h`, projected along `y`, the smaller `y` passing over; a link is a tangle without end points; the disc is a closed coordinate rectangle inside the open rectangle `(0, w) × (0, h)`, standing for the open strip. -/
def IsReidemeisterMove {a c : ℕ} (T T' : TangleB a c) : Prop :=
  (∃ positive, T.IsCurlMove positive T') ∨ T.IsTangencyMove T' ∨ T.IsTriplePointMove T'

end TangleB
