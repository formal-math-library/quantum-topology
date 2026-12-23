/-
Heights of crossingless matchings.
-/
import Canon.Khovanov.ArcAlgebra.Closure

/-!
# Heights of crossingless matchings

A crossingless matching of `2 n` points on a line gives a lattice path with `2 n` steps, one step up
at the left end of every arc and one step down at its right end.  The path ends on the axis on which
it starts and never goes below it: it is a Dyck path.  Its height between two neighbouring points is
the number of arcs that pass over the gap between them.

## Main definitions

* `Published3.matchingHeight a i`: the height of the matching `a` after the point `i`.
* `Published3.matchingArea a`: the sum of these heights.
-/

open KhovanovArc

namespace Published3

variable {n : ℕ}

/-- The **height** of the crossingless matching `a` after the point `i`: the number of arcs of `a`
that pass over the gap to the right of `i`, that is, that join `i` or a point to the left of `i`
with a point to the right of `i`.  It is the height, after the step at `i`, of the Dyck path that
goes one step up at the left end of every arc and one step down at its right end.

See more: standard notion (Klazar, On identities concerning the numbers of crossings and nestings of two edges
in matchings, arXiv:math/0503012, Section 3; Lemma 3.2(1): matchings by arcs over a line and Dyck
paths; Riche, Lectures on modular representation theory of reductive algebraic groups)
Convention: the `2 n` points are numbered from the left starting with `0`; after the last point the height is `0`. -/
def matchingHeight (a : Matching n) (i : Fin (2 * n)) : ℕ :=
  (Finset.univ.filter fun j : Fin (2 * n) => j ≤ i ∧ i < a.partner j).card

/-- The **area** under the Dyck path of the crossingless matching `a`, that is, between the path
with the steps `(1, 1)` and `(1, -1)` and the axis: the sum of the heights of `a` after all points.

See more: standard notion (Bu, Explicit Generating Functions for the Sum of the Areas Under Dyck and Motzkin
Paths (and for Their Powers), arXiv:2310.17026, Section 1, Definition 2: the area under a Dyck path)
Convention: the area is that of the whole region under the path, and not the number of squares between the path and the lowest path. -/
def matchingArea (a : Matching n) : ℕ :=
  ∑ i, matchingHeight a i

end Published3
