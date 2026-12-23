/-
The forest of the arcs of a crossingless matching.
-/
import Canon.Khovanov.ArcAlgebra.Closure

/-!
# The parent of an arc of a crossingless matching

The arcs of a crossingless matching of `2 n` points on a line are ordered by nesting.  Joining each
arc to the next arc around it gives a forest.

## Main definitions

* `Published3.Khovanov.IsAround a i j`: the arc that starts at `i` goes around the one that starts
  at `j`.
* `Published3.Khovanov.IsParentArc a i j`: it is the next arc around it.
-/

namespace Published3.Khovanov

open KhovanovArc

variable {n : ℕ}

/-- The arc of the matching `a` that starts at the point `i` goes around the arc that starts at the
point `j`: it starts further left and ends further right. -/
def IsAround (a : Matching n) (i j : Fin (2 * n)) : Prop :=
  i < j ∧ j < a.partner j ∧ a.partner j < a.partner i

/-- The arc of the crossingless matching `a` that starts at the point `i` is the parent of the arc
that starts at the point `j`: it goes around that arc and no arc lies between the two.  These are
the edges of the forest `Γ` on the arcs of `a`, in which two arcs are joined when reconnecting
their four end points gives a crossingless matching in which they lie side by side.

See more: khovanov-crossingless-matchings-cohomology p.7
Convention: an arc is given by its left end point; the source's edges have no direction, here the outer arc comes first. -/
def IsParentArc (a : Matching n) (i j : Fin (2 * n)) : Prop :=
  IsAround a i j ∧ ∀ k, ¬(IsAround a i k ∧ IsAround a k j)

end Published3.Khovanov
