/-
The faces of a virtual tangle diagram at which Reidemeister moves apply.
-/
import Canon.Published3.VirtualTangle.Diagram

/-!
# Kinks, bigons and triangles

A Reidemeister move that removes a crossing, removes two crossings or moves a strand across a
crossing applies at a small face of the diagram: a face with one, two or three sides, with a
condition on the over strands.

A face is described by its corners.  The dart `⟨c, p⟩` stands for the corner of the crossing `c`
between this dart and the next one counterclockwise.

## Main definitions

* `Published3.VirtualTangleDiagram.IsKink`: a face with one side, for the first move.
* `Published3.VirtualTangleDiagram.IsBigon`: a face with two sides, for the second move.
* `Published3.VirtualTangleDiagram.IsTriangle`: a face with three sides, for the third move.
-/

namespace Published3.VirtualTangleDiagram

variable {k : ℕ} (D : VirtualTangleDiagram k)

/-- The darts of a virtual tangle diagram: the four ends of strands at each of its crossings. -/
abbrev Dart : Type := Σ _ : Fin D.numCrossings, Fin 4

/-- The next dart counterclockwise at the same crossing. -/
def rot (x : D.Dart) : D.Dart := ⟨x.1, x.2 + 1⟩

/-- Whether a dart belongs to the over strand of its crossing. -/
def isOver (x : D.Dart) : Bool := decide (x.2 = 1 ∨ x.2 = 3) == D.oddOver x.1

/-- An arc joins the dart after `x` to `y`: it is a side of a face, which runs from the corner `x`
to the corner `y` with the face on its right. -/
def IsSide (x y : D.Dart) : Prop := D.arcs.pair (Sum.inr (D.rot x)) = Sum.inr y

/-- A **kink** of a virtual tangle diagram, at the corner `x`: an arc joins two neighbouring darts
of a crossing, so that it bounds a face with one side.  The first Reidemeister move removes it.

See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.33
See more: przytycki-skein-modules-handbook p.29
See more: standard notion (the monogon of the first Reidemeister move)
Convention: a corner of a face is named by the first of its two darts, counterclockwise; the face lies in the surface of discs around the crossings and bands along the arcs, so that virtual crossings do not matter. -/
def IsKink (x : D.Dart) : Prop := D.IsSide x x

/-- A removable **bigon** of a virtual tangle diagram, with the corners `x` and `y`: a face with two
sides, at two different crossings, such that one of the two strands is the over strand at both of
them.  The second Reidemeister move removes it.

See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.33
See more: przytycki-skein-modules-handbook p.29
See more: standard notion (the bigon of the second Reidemeister move)
Convention: a corner of a face is named by the first of its two darts, counterclockwise; the face lies in the surface of discs around the crossings and bands along the arcs, so that virtual crossings do not matter. -/
def IsBigon (x y : D.Dart) : Prop :=
  x.1 ≠ y.1 ∧ D.IsSide x y ∧ D.IsSide y x ∧ D.isOver (D.rot x) = D.isOver y

/-- A **triangle** of a virtual tangle diagram, with the corners `x`, `y` and `z`: a face with three
sides, at three different crossings, such that the strand along the side from `x` to `y` is the over
strand at both ends of this side.  The third Reidemeister move carries this strand across the third
crossing.

See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.21
See more: cdm-vassiliev-book p.33
See more: przytycki-skein-modules-handbook p.29
See more: standard notion (the triangle of the third Reidemeister move)
Convention: a corner of a face is named by the first of its two darts, counterclockwise, and the corners of a face follow each other clockwise; the top strand runs along the first side; the face lies in the surface of discs at the crossings and bands along the arcs, so virtual crossings do not matter. -/
def IsTriangle (x y z : D.Dart) : Prop :=
  (x.1 ≠ y.1 ∧ y.1 ≠ z.1 ∧ z.1 ≠ x.1) ∧ (D.IsSide x y ∧ D.IsSide y z ∧ D.IsSide z x) ∧
    D.isOver (D.rot x) = true ∧ D.isOver y = true

end Published3.VirtualTangleDiagram
