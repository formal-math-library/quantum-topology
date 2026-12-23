import Canon.BorderedKnot.KauffmanState

/-!
# Upper Kauffman states

A horizontal line cuts a knot diagram into an upper and a lower diagram. An upper Kauffman state
chooses a corner at every crossing of the upper diagram and some of the intervals into which the
knot divides the line, so that every bounded region of the upper diagram is chosen once.

## Main definitions

* `Published2.BorderedKnot.UpperRegion D j`: the regions of the upper diagram above the line `j`.
* `Published2.BorderedKnot.upperRegionOf D j p`: the region that contains an interval of a line.
* `Published2.BorderedKnot.IsUpperKauffmanState D j κ I`: the upper Kauffman states.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot Diagram

variable (D : MarkedSlicedDiagram)

/-- The regions of the part of a knot diagram above the line `j`: the intervals of the lines down to
this one, glued through the rows between them.

See more: ozsvath-szabo-kauffman-states-bordered p.7
Convention: lines are numbered from the top down, and the line `j` is the upper side of the row `j`. -/
def UpperRegion (j : ℕ) : Type :=
  Quot fun p q : {p : D.LineInterval // p.1.1 ≤ j} => D.IsGlued p.1 q.1

/-- The region of the upper diagram that contains the interval `p.2` of the line `p.1`.

See more: ozsvath-szabo-kauffman-states-bordered p.7
Convention: intervals are numbered from the left, from zero on; those off the upper diagram count to the unbounded region. -/
def upperRegionOf (j : ℕ) (p : ℕ × ℕ) : UpperRegion D j :=
  if h : (p.1 ≤ D.word.length ∧ p.2 ≤ simpleEnds (Sliced.layer D.word p.1) true) ∧ p.1 ≤ j then
    Quot.mk _ ⟨⟨p, h.1⟩, h.2⟩
  else Quot.mk _ ⟨⟨(0, 0), Nat.zero_le _, Nat.zero_le _⟩, Nat.zero_le _⟩

/-- The region of the upper diagram at the corner `q` of the crossing in the row `i`.

See more: ozsvath-szabo-kauffman-states-bordered p.7 -/
def upperCornerRegion (j i : ℕ) (q : Corner) : UpperRegion D j :=
  let c := pieceIndex (Sliced.layer D.word i)
  match q with
  | .north => upperRegionOf D j (i, c)
  | .south => upperRegionOf D j (i + 1, c)
  | .west => upperRegionOf D j (i, c - 1)
  | .east => upperRegionOf D j (i, c + 1)

/-- An **upper Kauffman state** of the part of a knot diagram above the line `j`: a corner `κ i` at
each of its crossings and a basic idempotent `I`, a set of half as many intervals of the line as it
has points. The corners and the intervals of `I` lie in distinct bounded regions of the upper
diagram, and every bounded region contains one of them.

See more: ozsvath-szabo-kauffman-states-bordered p.7
Convention: crossings are numbered from the top down, from zero on. -/
def IsUpperKauffmanState (j : ℕ) (κ : Fin (D.crossingRows.countP (· < j)) → Corner)
    (I : IdemState (simpleEnds (Sliced.layer D.word j) true)
      (simpleEnds (Sliced.layer D.word j) true / 2)) : Prop :=
  Set.BijOn (Sum.elim (fun i : Fin _ => upperCornerRegion D j (D.crossingRows.getD i 0) (κ i))
    fun t : I.1 => upperRegionOf D j (j, t)) Set.univ {upperRegionOf D j (0, 0)}ᶜ

end Published2.BorderedKnot
