/-
The second Reidemeister move at two given arcs of a link diagram.
-/
import Canon.Diagram.Isthmus
import Canon.Lemmas.Links2.BigonMove.Arcs

/-!
# Pushing one strand of a diagram across another

The second Reidemeister move pushes one strand of a link diagram across another one that runs along
the same region.  This creates two crossings, which are the corners of a new region with two sides.
Here the move is made at two given arcs of a combinatorial link diagram, with or without directions
on the strands.  That two diagrams differ by some second Reidemeister move is `Diagram.PD.IsOmega2`.

An arc is given by one of its two ends, a dart. Followed from this dart, the arc has one region on
its right, and the dart names this region too: two darts name the same region if they lie on one
cycle of `Diagram.PD.nextCorner`.

## Main definitions

* `Published2.BigonMove.push D a b above`: the diagram `D` after the strand through `a` has been
  pushed across the strand through `b`.
* `Published2.BigonMove.pushOrientation`: the directions of the strands after the move.
-/

open Diagram

namespace Published2.BigonMove

/-- The link diagram obtained from `D` by the second Reidemeister move that pushes the strand
through the dart `a` across the strand through the dart `b`, inside a region that lies on the right
of both arcs; it passes over the other strand if `above` is true and under it otherwise.

The crossings of `D` are kept and two are added.  The pushed arc, followed from `a`, meets the first
of them and then the second; the other arc, followed from `b`, meets the second and then the first.

See more: cdm-vassiliev-book p.21
See more: birman-brendle-braids-survey p.14
Convention: the move is made between two different arcs that end at crossings; the ends at a new crossing are numbered counterclockwise, at the first from the end towards `a` and at the second from the end towards `b`. -/
def push (D : PD) (a b : D.Dart) (above : Bool) (hab : a ≠ b) (hface : D.nextCorner.SameCycle a b) :
    PD where
  numCrossings := D.numCrossings + 2
  edge := arcs D.edge a b
  edge_edge := arcs_arcs D.edge_edge D.edge_ne hab (ne_edge_of_sameCycle D hface)
  edge_ne := arcs_ne D.edge_edge D.edge_ne hab (ne_edge_of_sameCycle D hface)
  isOver d := Fin.addCases (motive := fun _ => Bool) (fun c => D.isOver (c, d.2))
    (fun k => ![d.2 == 0 || d.2 == 2, d.2 == 1 || d.2 == 3] k == above) d.1
  isOver_rot c i := by
    induction c using Fin.addCases with
    | left c =>
      simp only [Fin.addCases_left]
      exact D.isOver_rot c i
    | right k =>
      simp only [Fin.addCases_right]
      revert above k i
      decide
  loops := D.loops
  planar := ⟨isPlanarPairing_arcs D hab hface⟩

/-- The directions of the strands of the diagram `D` after the second Reidemeister move
`Published2.BigonMove.push`: every strand keeps its direction, also along its new pieces, and so
does every component without crossings.

See more: cdm-vassiliev-book p.21
See more: birman-brendle-braids-survey p.14 -/
def pushOrientation (D : PD) (o : D.Orientation) (a b : D.Dart) (above : Bool) (hab : a ≠ b)
    (hface : D.nextCorner.SameCycle a b) : (push D a b above hab hface).Orientation where
  out := directions o.out a b
  out_edge := directions_arcs o.out_edge
  out_opp d := directions_opp (fun c i => o.out_opp (c, i)) a b d.1 d.2
  loopDir := o.loopDir

end Published2.BigonMove
