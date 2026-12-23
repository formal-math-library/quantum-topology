import Canon.BorderedKnot.KauffmanState

/-!
# Regions at the marked edge and contributions of corners

Two regions of a decorated knot diagram meet its marked edge: the unbounded one and one bounded
region. No corner of a Kauffman state lies in them. Every corner of a crossing contributes to the
Maslov and to the Alexander grading of the states that choose it.

## Main definitions

* `Published2.BorderedKnot.outerRegion D`, `Published2.BorderedKnot.innerRegion D`: the two regions.
* `Published2.BorderedKnot.maslovContribution D i q`,
  `Published2.BorderedKnot.alexanderContribution D i q`: the contributions of the corner `q` of the
  crossing `i`.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot Diagram

variable (D : MarkedSlicedDiagram)

/-- The unbounded region of a knot diagram, which meets the marked edge.

See more: ozsvath-szabo-kauffman-states-bordered p.5 -/
def outerRegion : D.Region :=
  D.regionOf (0, 0)

/-- The bounded region of a knot diagram that meets the marked edge. The marked edge runs through
the global minimum in the last row, and the region lies above that minimum.

See more: ozsvath-szabo-kauffman-states-bordered p.5 -/
def innerRegion : D.Region :=
  D.regionOf (D.word.length - 1, 1)

/-- The contribution of the corner `q` of the crossing `i` to the Maslov grading of the Kauffman
states that choose it. A negative crossing has the opposite values of the positive one with the same
directions.

See more: ozsvath-szabo-kauffman-states-bordered p.5
Convention: crossings are numbered from the top down, from zero on. -/
def maslovContribution (i : Fin D.numCrossings) (q : Corner) : ℤ :=
  let j := D.crossingRows.getD i 0
  let v := q.maslov (upwardPoints (D.dir.getD (j + 1) [])) (pieceIndex (Sliced.layer D.word j))
  if pieceKind (Sliced.layer D.word j) = .crossNeg then -v else v

/-- The contribution of the corner `q` of the crossing `i` to the Alexander grading of the Kauffman
states that choose it: zero or one half up to sign.

See more: ozsvath-szabo-kauffman-states-bordered p.5
Convention: crossings are numbered from the top down, from zero on. -/
def alexanderContribution (i : Fin D.numCrossings) (q : Corner) : ℚ :=
  let j := D.crossingRows.getD i 0
  let v := q.alexander (upwardPoints (D.dir.getD (j + 1) [])) (pieceIndex (Sliced.layer D.word j))
  if pieceKind (Sliced.layer D.word j) = .crossNeg then -v else v

end Published2.BorderedKnot
