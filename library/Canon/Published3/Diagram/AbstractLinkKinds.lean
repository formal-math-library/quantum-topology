/-
Knot diagrams, plane diagrams and positive diagrams among the abstract link diagrams.
-/
import Canon.Diagram.Basic
import Canon.Published3.Diagram.AbstractLinkDiagram
import Mathlib.Logic.Relation

/-!
# Kinds of abstract link diagrams

An abstract link diagram may be a diagram of a knot, it may be a diagram of a link in the plane,
and, if its curves have directions, it may be positive.

## Main definitions

* `Published3.AbstractLinkDiagram.IsKnotDiagram`: the diagram is a single closed curve.
* `Published3.AbstractLinkDiagram.IsPlanar`: the diagram can be drawn in the plane.
* `Published3.OrientedAbstractLinkDiagram.IsPositive`: all crossings are positive.
-/

namespace Published3

namespace AbstractLinkDiagram

/-- An abstract link diagram is a **knot diagram** when it is one closed curve: a single circle
without crossings, or a diagram with crossings and no such circle in which any two ends of arcs are
joined by a way that runs along arcs and straight on across crossings.

See more: carter-kamada-saito-stable-equivalence p.3 -/
def IsKnotDiagram (A : AbstractLinkDiagram) : Prop :=
  (A.numCrossings = 0 ∧ A.loops = 1) ∨
    (A.numCrossings ≠ 0 ∧ A.loops = 0 ∧
      ∀ x y, Relation.EqvGen (fun x y => y = A.edge x ∨ y = (x.1, x.2 + 2)) x y)

/-- An abstract link diagram is **planar** when its surface embeds in the sphere, so that it is a
link diagram in the plane, without virtual crossings.  This is Euler's formula for each connected
piece: with `v` crossings the piece has `v + 2` faces, the boundary circles of its surface.

See more: carter-kamada-saito-stable-equivalence p.8
See more: carter-kamada-saito-stable-equivalence p.9
Convention: a surface with several pieces embeds in the sphere when each piece does; the closed curves without crossings always do. -/
def IsPlanar (A : AbstractLinkDiagram) : Prop := Diagram.IsPlanarPairing A.edge

instance (A : AbstractLinkDiagram) : Decidable A.IsPlanar :=
  inferInstanceAs (Decidable (Diagram.IsPlanarPairing A.edge))

end AbstractLinkDiagram

namespace OrientedAbstractLinkDiagram

/-- An oriented abstract link diagram is **positive** when all its crossings are positive: at each
crossing a quarter turn counterclockwise takes the direction of the over strand to the direction of
the under strand.  So the end at which the over strand leaves the crossing is followed, in the
cyclic order, by the end at which the under strand leaves.

See more: rasmussen-slice-genus p.14
See more: rasmussen-slice-genus p.1
Convention: a crossing is positive by the right-handed rule, as for `Diagram.PD.sign`; a diagram without crossings is positive. -/
def IsPositive (X : OrientedAbstractLinkDiagram) : Prop :=
  ∀ c i, X.isOver (c, i) = true → X.out (c, i) = true → X.out (c, i + 1) = true

instance (X : OrientedAbstractLinkDiagram) : Decidable X.IsPositive := by
  unfold IsPositive
  infer_instance

end OrientedAbstractLinkDiagram

end Published3
