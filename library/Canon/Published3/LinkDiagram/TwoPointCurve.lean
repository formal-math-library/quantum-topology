import Canon.Diagram.Basic

/-!
# Parts of a link diagram with two ends

A closed curve on the sphere that meets a link diagram in two points, away from the crossings,
cuts it into two parts with two ends each.  Along such a curve a diagram of a knot sum falls into
the diagrams of the two knots, each of them cut open.

## Main definitions

* `Published3.LinkDiagram.IsTwoEndedPart D S u v`: the crossings in `S` are those on one side of
  such a curve, and the two ends are the arcs that leave them at `u` and `v`.
-/

namespace Published3.LinkDiagram

open Diagram

/-- The crossings in `S` and the arcs between them are the part of the link diagram `D` on one side
of a closed curve on the sphere that **meets the diagram in exactly two points**, none of them a
crossing.  The two ends of this part are arcs that leave its crossings at the darts `u` and `v`.

If the curve meets two different arcs, these are the only arcs that lead out of `S`.  If it meets
one arc twice, then `u` and `v` are the two ends of this arc, and no arc leads out of `S`.

See more: purcell-hyperbolic-knot-theory p.18
Convention: there is a crossing in `S`; a piece of the diagram that the curve does not meet may lie on either side of it, and components without crossings are left out. -/
def IsTwoEndedPart (D : PD) (S : Finset D.Crossing) (u v : D.Dart) : Prop :=
  (u.1 ∈ S ∧ v.1 ∈ S) ∧
    ((∀ d : D.Dart, d.1 ∈ S → ((D.edge d).1 ∉ S ↔ d = u ∨ d = v)) ∨
      D.edge u = v ∧ ∀ d : D.Dart, d.1 ∈ S → (D.edge d).1 ∈ S)

instance (D : PD) (S : Finset D.Crossing) (u v : D.Dart) : Decidable (IsTwoEndedPart D S u v) := by
  unfold IsTwoEndedPart
  infer_instance

end Published3.LinkDiagram
