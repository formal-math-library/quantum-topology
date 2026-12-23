import Canon.Diagram.Basic

/-!
# The standard diagram of the Hopf link

The Hopf link is drawn with two crossings: two round circles of the plane overlap, and each passes
over the other at one of the two points where they meet.

## Main definitions

* `Published.LinkDiagram.hopf`: this diagram, as a code.
* `Published.LinkDiagram.hopfOrientation`: the orientation in which both circles run
  counterclockwise. Both crossings are negative, so the oriented diagram is one of the negative
  Hopf link.
-/

namespace Published.LinkDiagram

open Diagram

/-- The standard diagram of the Hopf link. A left and a right circle of the same size meet in an
upper point, the crossing `0`, and in a lower point, the crossing `1`. The right circle is the over
strand at the upper crossing and the left circle at the lower one.

At either crossing the ends `0` and `2` lie on the left circle and the ends `1` and `3` on the right
circle. The end `0` is the one at which the left circle, run counterclockwise, leaves the crossing:
it points to the upper left at the crossing `0` and to the upper right at the crossing `1`. The four
arcs therefore join the end `i` of one crossing to the end `2 - i` of the other.

See more: ren-willis-khovanov-homology-exotic p.69
See more: cdm-vassiliev-book p.20
Convention: the picture is recorded by its code; it has no component without crossings, and exchanging over and under at both crossings gives the same diagram on the sphere. -/
def hopf : PD where
  numCrossings := 2
  edge d := (1 - d.1, 2 - d.2)
  isOver := PD.overOfOdd fun c => c == 0
  loops := 0
  planar := ⟨by decide⟩

/-- The orientation of the standard diagram of the Hopf link in which both circles run
counterclockwise. Both crossings are negative, so that this is a diagram of the negative Hopf link,
whose linking number is `-1`.

See more: ren-willis-khovanov-homology-exotic p.69
See more: cdm-vassiliev-book p.22 -/
def hopfOrientation : hopf.Orientation where
  out d := d.2 == 0 || d.2 == if d.1.val = 0 then 1 else 3
  out_edge := by decide
  out_opp := by decide
  loopDir := Fin.elim0

end Published.LinkDiagram
