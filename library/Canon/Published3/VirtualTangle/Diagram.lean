/-
Virtual tangle diagrams: crossings joined to one another and to the ends of the tangle.
-/
import Canon.BarNatan.TangleDiagram

/-!
# Virtual tangle diagrams

A virtual tangle diagram is a picture of strands in a disk with two kinds of double points:
crossings, at which one strand passes over the other, and virtual crossings, at which two strands
just pass each other.  A strand may be rerouted through virtual crossings, so that only the
crossings count and the way in which the strands join them to one another and to the ends on the
boundary of the disk.  This is what is recorded here; no virtual crossing appears in the record.

## Main definitions

* `Published3.VirtualTangleDiagram k`: the unoriented virtual tangle diagrams with `k` ends.
* `Published3.VirtualTangleDiagram.IsIso`: two records of one diagram.
-/

namespace Published3

/-- A **virtual tangle diagram** with `k` ends, without orientation.  It is a picture of strands in
a disk, with the `k` ends of strands on the boundary numbered along the boundary, in which every
double point is a crossing, with an over and an under strand, or a virtual crossing.  The record
holds the crossings and the arcs between them.  The four ends of strands at a crossing are its
darts `0`, `1`, `2`, `3`, counterclockwise; the darts `0` and `2` lie on one strand through the
crossing and the darts `1` and `3` on the other, and `oddOver` tells whether the latter is the over
strand.

Outside small disks around the crossings the strands form a wiring diagram `arcs`, whose inputs
are these small disks with their four darts and whose output is the disk with its `k` ends: it
pairs the two ends of every arc and counts the closed curves without crossings.  Every wiring
diagram is allowed, planar or not, since arcs may pass each other at virtual crossings.  The
virtual crossings are not part of the record, so two pictures that differ by rerouting an arc
through virtual crossings have the same record.

See more: standard textbooks
Convention: the combinatorial form, without virtual crossings, so that rerouting an arc through virtual crossings does not change the diagram; the darts `0` to `3` of a crossing are counterclockwise, `oddOver` holds iff the strand through `1` and `3` is over; all ends are numbered in one list. -/
structure VirtualTangleDiagram (k : ℕ) where
  /-- The number of crossings. -/
  numCrossings : ℕ
  /-- The wiring diagram of the arcs outside small disks around the crossings. -/
  arcs : BarNatan.ArcDiagram (Fin numCrossings) (fun _ => 4) k
  /-- Whether the strand through the darts `1` and `3` is the over strand. -/
  oddOver : Fin numCrossings → Bool

namespace VirtualTangleDiagram

variable {k : ℕ}

/-- Two records of one virtual tangle diagram: they have equally many closed curves without
crossings, and they differ by a renumbering `e` of the crossings together with a rotation `r c` of
the numbering of the four darts at each crossing `c`, which carry arcs to arcs and over strands to
over strands.  The ends keep their numbers.

See more: standard textbooks
Convention: the ends on the boundary are fixed, and the crossings are matched by a bijection that keeps the counterclockwise order of the darts and the over strands. -/
def IsIso (D D' : VirtualTangleDiagram k) : Prop :=
  D.arcs.loops = D'.arcs.loops ∧
    ∃ (e : Fin D.numCrossings ≃ Fin D'.numCrossings) (r : Fin D.numCrossings → Fin 4),
      (∀ x, D'.arcs.pair (BarNatan.TangleDiagram.relabel e r x) =
        BarNatan.TangleDiagram.relabel e r (D.arcs.pair x)) ∧
      ∀ c, D'.oddOver (e c) = (D.oddOver c != decide (r c = 1 ∨ r c = 3))

/-- Whether two records are records of one diagram can be decided: there are finitely many ways to
match the crossings and to turn their darts. -/
instance IsIso.instDecidable (D D' : VirtualTangleDiagram k) : Decidable (IsIso D D') :=
  inferInstanceAs (Decidable (_ ∧ _))

end VirtualTangleDiagram

end Published3
