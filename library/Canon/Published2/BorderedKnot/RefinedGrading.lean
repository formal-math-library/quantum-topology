/-
The refined grading of a partial Kauffman state of a braid.
-/
import Canon.BorderedKnot.Crossing

/-!
# The refined grading of a word of crossings

The bimodules of crossings have a refined Alexander grading, a vector with one coordinate for each
strand.  In a product of such bimodules, that of a braid, the gradings of the corners add up along
the strands.

## Main definition

* `Published2.BorderedKnot.refinedGrading w p`: four times the coordinate, at the point `p` of
  the line below the braid, of the refined grading of the corners `w`.
-/

namespace Published2.BorderedKnot

open _root_.BorderedKnot

/-- Four times the *refined grading* of a generator of a product of bimodules of crossings, as a
vector with a coordinate for every point `p` of the line below them.  The generator is the list `w`
of its corners, one for each crossing from the top down; an entry `(i, ε, q)` is the corner `q` of a
crossing of the strands `i` and `i + 1`, which is positive when `ε` is `true` and negative when it
is `false`.

Every crossing exchanges the coordinates of its two strands and then adds the grading of its corner
there, for a negative crossing with the opposite sign.  So the coordinate at `p` is the sum of the
gradings of the corners along the strand that ends in `p`.

See more: ozsvath-szabo-kauffman-states-bordered p.46 ; ozsvath-szabo-kauffman-states-bordered p.53
See more: ozsvath-szabo-kauffman-states-bordered p.67
Convention: the factor four keeps the coordinates integral, as for the grading of a corner; the corners need not belong to a partial Kauffman state. -/
def refinedGrading (w : List (ℕ × Bool × Corner)) : ℕ → ℤ :=
  w.foldl (fun v c p => v (Equiv.swap c.1 (c.1 + 1) p) + (if c.2.1 then 1 else -1) *
    if p = c.1 then c.2.2.grading.1 else if p = c.1 + 1 then c.2.2.grading.2 else 0) 0

end Published2.BorderedKnot
