/-
The first Reidemeister move at a given strand of a link diagram.
-/
import Canon.Lemmas.Links2.CurlMove.Arcs

/-!
# Adding a curl to a strand of a diagram

The first Reidemeister move puts a curl, also called a kink, into a strand of a link diagram: the
strand crosses itself once, and the loop from the crossing back to it bounds a region. Here the move
is made at a given strand of a combinatorial link diagram.

## Main definitions

* `Published2.CurlMove.add D place positive`: the diagram `D` with a curl of the given sign added.
-/

open Diagram

namespace Published2.CurlMove

/-- The link diagram obtained from `D` by adding a **curl** to one strand, at `place`: on the arc
that starts at a given dart, or on a given component without crossings. The curl is positive if
`positive` is true and negative otherwise; its sign is the local writhe of its crossing, which does
not depend on the direction of the strand.

The crossings of `D` are kept and one is added. The strand, followed from the given dart, passes the
new crossing, runs around a loop on its left and passes the new crossing again.

See more: cdm-vassiliev-book p.21
Convention: the loop lies on the left of the arc followed from the given dart, so the dart at the other end of the arc gives the curl with its loop on the other side; the ends at the new crossing are numbered so that the loop joins the ends `0` and `1`. -/
def add (D : PD) (place : D.Dart ⊕ Fin D.loops) (positive : Bool) : PD where
  numCrossings := D.numCrossings + 1
  edge := place.elim (arcs D.edge) fun _ => arcsBeside D.edge
  edge_edge := by
    cases place
    · exact arcs_arcs D.edge_edge D.edge_ne _
    · exact arcsBeside_arcsBeside D.edge_edge
  edge_ne := by
    cases place
    · exact arcs_ne D.edge_ne _
    · exact arcsBeside_ne D.edge_ne
  isOver d := Fin.lastCases (motive := fun _ => Bool) ((d.2 == 1 || d.2 == 3) == positive)
    (fun c => D.isOver (c, d.2)) d.1
  isOver_rot c i := by
    induction c using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_last]
      revert positive i
      decide
    | cast c =>
      simp only [Fin.lastCases_castSucc]
      exact D.isOver_rot c i
  loops := place.elim (fun _ => D.loops) fun _ => D.loops - 1
  planar := ⟨by
    cases place
    · exact isPlanarPairing_arcs D _
    · exact isPlanarPairing_arcsBeside D⟩

end Published2.CurlMove
