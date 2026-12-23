/-
The spans and the directions of the crossings of a long w-knot.
-/
import Canon.WKnot.Expansion

/-!
# Spans and directions of the crossings of a long w-knot

The span of a crossing of a long w-knot is the part of the knot between its two visits of the
crossing.  Bar-Natan and Dancso, *Finite type invariants of w-knotted objects I*, Definition 3.23,
record by a matrix which lower strands lie in which spans, and by a sign which strand of a crossing
comes first; the two give the Alexander polynomial.

## Main definitions

* `Published2.WKnot.spanMatrix K`: the matrix of spans of the diagram `K`.
* `Published2.WKnot.direction K i`: the direction of the crossing `i` of the diagram `K`.
-/

namespace Published2.WKnot

open _root_.WKnot (LongGaussDiagram)

/-- The matrix of spans `T` of a long w-knot diagram `K`.  Its rows and columns are the crossings
of `K`, and the entry `T i j` is `1` if the diagram passes under at the crossing `j` at a time
strictly between its two visits of the crossing `i`, and `0` otherwise.  On the Gauss diagram of
`K`, the head of the arrow `j` then lies strictly between the two ends of the arrow `i`.

See more: bar-natan-dancso-w-knotted-i p.36
Convention: the crossings are numbered from `0` in the order of their over passages; the source takes an arbitrary numbering. -/
def spanMatrix (K : LongGaussDiagram) : Matrix (Fin K.crossings) (Fin K.crossings) ℤ :=
  Matrix.of fun i j => if K.InSpan i j then 1 else 0

/-- The direction `d_i` of the crossing `i` of a long w-knot diagram: `1` if the diagram visits
the over strand of the crossing before its under strand, and `-1` otherwise.  On the Gauss diagram
it is `1` for an arrow whose tail comes before its head along the line.

See more: bar-natan-dancso-w-knotted-i p.36
Convention: the crossings are numbered from `0` in the order of their over passages. -/
def direction (K : LongGaussDiagram) (i : Fin K.crossings) : ℤ :=
  if K.position (Sum.inl i) < K.position (Sum.inr i) then 1 else -1

end Published2.WKnot
