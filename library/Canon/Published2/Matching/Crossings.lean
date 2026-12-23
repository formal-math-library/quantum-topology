import Mathlib.Data.Fintype.Prod

/-!
# The number of crossings of a matching

* `Published2.Matching.crossings f`: the number of pairs of crossing chords, for the matching of the
  points of a finite linear order that joins each point `x` to `f x`.
-/

namespace Published2.Matching

/-- The **number of crossings** of a matching of the points of a line, given by the map `f` from
each point to its partner: the number of pairs of chords with ends `x < y < f x < f y`.  If the line
is closed up to a circle, then this is the number of intersections of the chords of a chord diagram.

See more: cdm-vassiliev-book p.117
See more: standard notion (Chen, Deng, Du, Stanley and Yan, Crossings and nestings of matchings and partitions, 2007)
Convention: the points are those of any finite linear order. -/
def crossings {α : Type*} [LinearOrder α] [Fintype α] (f : α → α) : ℕ :=
  (Finset.univ.filter fun p : α × α => p.1 < p.2 ∧ p.2 < f p.1 ∧ f p.1 < f p.2).card

end Published2.Matching
