import Canon.Diagram.Circle
import Canon.Diagram.Isthmus
import Canon.Diagram.SeifertResolution
import Mathlib.Logic.Relation

/-!
# Seifert circles and incoherent pairs

Seifert's algorithm smooths every crossing of an oriented link diagram in the way that respects the
directions of the strands.  What is left are disjoint oriented circles on the sphere, the Seifert
circles, and each edge of the diagram lies on one of them.  Any two bound an annulus; they are
incoherent when it lies on the same side of both.

## Main definitions

* `Published2.SeifertCircle.through D o d`: the Seifert circle that contains the edge at the dart
  `d`.
* `Published2.SeifertCircle.IsIncoherent D o C C'`: the Seifert circles `C` and `C'` are
  incoherently oriented.
-/

namespace Published2.SeifertCircle

open Diagram

/-- The **Seifert circle through an edge** of the oriented link diagram `(D, o)`: the one of the
circles left by the smoothing of all crossings that respects the orientation on which the edge at
the dart `d` lies.

See more: birman-brendle-braids-survey p.14
Convention: an edge is given by one of its two darts, the ends of strands at the crossings. -/
def through (D : PD) (o : D.Orientation) (d : D.Dart) : D.Circle (D.seifertResolution o) :=
  D.dartCircle (D.seifertResolution o) d

/-- The Seifert circles `C` and `C'` of the oriented link diagram `(D, o)`, drawn on the sphere, are
**incoherent**: they are different, and the annulus between them lies on the right of both or on
the left of both, so that they run around it in opposite directions.

The annulus is found by a walk from `C` to `C'` that crosses neither of them: around a region of
the diagram from corner to corner, and across the edges of the other circles.  The dart `x` stands
for the corner on the right of the edge that leaves its crossing at `x`.  So the walk leaves `C` at
a corner `a` on its right if `C` leaves the crossing at `a`, and on its left if `C` arrives there;
and likewise for `C'` and the last corner `b`.

See more: birman-brendle-braids-survey p.13
Convention: a code does not tell how the pieces of a diagram lie on the sphere, so only circles of one piece can be incoherent. -/
def IsIncoherent (D : PD) (o : D.Orientation) (C C' : D.Circle (D.seifertResolution o)) : Prop :=
  C ≠ C' ∧ ∃ a b, through D o a = C ∧ through D o b = C' ∧ o.out a = o.out b ∧
    Relation.EqvGen (fun x y => y = D.nextCorner x ∨
      (y = D.edge x ∧ through D o x ≠ C ∧ through D o x ≠ C')) a b

end Published2.SeifertCircle
