/-
The permutation of the darts of a link diagram that runs through the Seifert circles.
-/
import Canon.Diagram.SeifertResolution

/-!
# The Seifert circles as cycles of a permutation

Seifert's algorithm smooths every crossing of an oriented link diagram in the way that respects the
directions of the strands.  A walk along the diagram that turns at every crossing as the smoothing
says runs around one of the Seifert circles.

## Main definitions

* `Published2.YamadaVogel.seifertPerm D o`: one step of this walk, a permutation of the darts of
  `D`.
-/

open Diagram

namespace Published2.YamadaVogel

/-- The permutation of the darts of the oriented link diagram `(D, o)` that runs through its Seifert
circles. From the dart `d` it goes along the arc to the other end, and from there to the dart of the
same crossing with which the smoothing that respects the orientation joins this end.

A dart is an end of an arc at a crossing. Every Seifert circle that meets a crossing is a cycle of
the permutation, through the darts at which it leaves a crossing; a second cycle, through the darts
at which it arrives, runs backwards around the same circle.

See more: birman-brendle-braids-survey p.14 -/
def seifertPerm (D : PD) (o : D.Orientation) : Equiv.Perm D.Dart :=
  D.smoothPerm (D.seifertResolution o) * D.edgePerm

end Published2.YamadaVogel
