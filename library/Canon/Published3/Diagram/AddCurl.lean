/-
A curl put on a strand of an oriented link diagram.
-/
import Canon.Lemmas.Links2.CurlMove.Directions
import Canon.Published2.CurlMove

/-!
# Adding a curl to an oriented diagram

The first Reidemeister move, in the direction that makes the diagram larger, puts a small loop with
one crossing, a curl or kink, on a strand.  `Published2.CurlMove.add` is the diagram with the curl;
here its strands get the directions that they had in the old diagram.

## Main definition

* `Published3.addOrientedCurl`: an oriented link diagram with a curl put on one of its strands.
-/

open Diagram Published2.CurlMove

namespace Published3

/-- The **oriented link diagram with a curl added** at `place`, which is the arc through a given
dart or a given component without crossings, by an oriented first Reidemeister move.  All strands
keep their directions, and the strand also runs around the new loop, counterclockwise if `ccw` is
true and clockwise otherwise; the new crossing is positive if `positive` is true and negative
otherwise.

See more: khovanov-functor-valued-tangles p.28
See more: goussarov-polyak-viro-virtual p.3
See more: coward-lackenby-upper-bound p.1
Convention: this is the first Reidemeister move in the direction that adds the curl; the arc may be named by either of its two ends. -/
def addOrientedCurl (X : Σ D : PD, D.Orientation) (place : X.1.Dart ⊕ Fin X.1.loops)
    (ccw positive : Bool) : Σ D : PD, D.Orientation :=
  ⟨add X.1 (place.map (fun d => if X.2.out d = ccw then d else X.1.edge d) id) positive,
    { out := directions X.2.out ccw
      out_edge := match place with
        | .inl d => directions_arcs X.2.out_edge (by
            beta_reduce
            split_ifs with h
            · exact h
            · rw [X.2.out_edge, Bool.eq_not_of_ne h, Bool.not_not])
        | .inr _ => directions_arcsBeside X.2.out_edge
      out_opp := directions_opp X.2.out_opp
      loopDir := match place with
        | .inl _ => X.2.loopDir
        | .inr l => fun j => X.2.loopDir
            (((l.cast (Nat.sub_add_cancel l.pos).symm).succAbove j).cast
              (Nat.sub_add_cancel l.pos)) }⟩

end Published3
