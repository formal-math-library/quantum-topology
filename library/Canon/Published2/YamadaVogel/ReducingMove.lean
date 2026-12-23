/-
Reducing arcs, defect regions and reducing moves of the Yamada-Vogel algorithm.
-/
import Canon.Published2.BigonMove
import Canon.Published2.SeifertCircle

/-!
# The Yamada-Vogel algorithm

The algorithm of Yamada and Vogel turns any oriented link diagram into a closed braid. As long as
two Seifert circles of the diagram are incoherent, there is a region of the Seifert picture in which
an arc joins two such circles, a reducing arc. A reducing move slides one of the two circles over or
under the other one along this arc.

## Main definitions

* `Published2.YamadaVogel.IsReducingArc D o a b`: an arc from the edge at the dart `a` to the edge
  at the dart `b` is a reducing arc.
* `Published2.YamadaVogel.HasDefectRegion D o`: some region admits a reducing arc.
* `Published2.YamadaVogel.IsReducingMove X Y`: the oriented diagram `Y` is `X` after a reducing
  move.
-/

open Diagram

namespace Published2.YamadaVogel

/-- The arc that crosses one region of the oriented link diagram `(D, o)` from the edge at the dart
`a` to the edge at the dart `b` is a **reducing arc**: it joins two incoherent Seifert circles.  The
region lies on the right of both edges, each followed from the given dart.

The regions of the diagram are those of its Seifert picture, which consists of the Seifert circles
and of one arc for every crossing.  So a reducing arc meets this picture in its ends only.

See more: birman-brendle-braids-survey p.14
Convention: the ends of the arc lie on edges that meet a crossing; the code does not tell in which region a component without crossings lies. -/
def IsReducingArc (D : PD) (o : D.Orientation) (a b : D.Dart) : Prop :=
  D.nextCorner.SameCycle a b ∧
    SeifertCircle.IsIncoherent D o (SeifertCircle.through D o a) (SeifertCircle.through D o b)

/-- The Seifert picture of the oriented link diagram `(D, o)` has a **defect region**: a region that
admits a reducing arc.

See more: birman-brendle-braids-survey p.14 -/
def HasDefectRegion (D : PD) (o : D.Orientation) : Prop :=
  ∃ a b, IsReducingArc D o a b

/-- The two edges joined by a reducing arc are different. -/
theorem IsReducingArc.ne {D : PD} {o : D.Orientation} {a b : D.Dart} (h : IsReducingArc D o a b) :
    a ≠ b :=
  fun hab => h.2.1 (congrArg _ hab)

/-- The oriented link diagram `Y` arises from the oriented link diagram `X` by a **reducing move**:
a second Reidemeister move that slides one of two incoherent Seifert circles over or under the other
along a reducing arc, which creates two crossings.

See more: birman-brendle-braids-survey p.14
Convention: the numbering of the crossings and of their ends is immaterial, and so is the direction of a component without crossings, which an isotopy of the sphere can reverse. -/
def IsReducingMove (X Y : Σ D : PD, D.Orientation) : Prop :=
  ∃ (a b : X.1.Dart) (above : Bool) (h : IsReducingArc X.1 X.2 a b),
    PD.IsoCarrying (BigonMove.push X.1 a b above h.ne h.1) Y.1
      (BigonMove.pushOrientation X.1 X.2 a b above h.ne h.1).out Y.2.out

end Published2.YamadaVogel
