/-
Deletion of one chord of a chord diagram on strands.
-/
import Canon.StrandChord.Operations

/-!
# Deletion of a chord on strands

A chord of a chord diagram on strands joins two strands, or has both end points on one strand. When
it is deleted, the end points of the other chords keep their order along the strands.

## Main definitions

* `Published2.StrandChordDeletion.JoinsStrands c a b`: the chord `c` joins the strands `a` and `b`.
* `Published2.StrandChordDeletion.deleteChord D c`: the diagram `D` without its chord `c`.
-/

namespace Published2.StrandChordDeletion

open StrandChord

variable {ι : Type*}

/-- The chord `c` **joins the strands** `a` and `b`: one of its end points lies on `a` and the
other on `b`. A chord joins a strand to itself when both its end points lie on it.

See more: cdm-vassiliev-book p.161
Convention: in the source the two strands of a horizontal chord differ; here they may agree. -/
def JoinsStrands (c : Sym2 (ι × ℕ)) (a b : ι) : Prop :=
  c.map Prod.fst = s(a, b)

/-- The chord diagram obtained from a chord diagram `D` on strands by **deleting the chord** `c`:
the other chords stay, with their end points in the same order along each strand.

See more: cdm-vassiliev-book p.174
Convention: the source deletes a chord of a diagram on a circle; here the skeleton is a family of strands. A pair of points that is not a chord of `D` deletes nothing. -/
def deleteChord [DecidableEq ι] (D : Diagram ι) (c : Sym2 (ι × ℕ)) : Diagram ι :=
  Diagram.ofRaw (D.chords.erase c)

end Published2.StrandChordDeletion
