/-
Noncrossing matchings of coloured points.
-/
import Canon.Combinatorics.NoncrossingPartition

/-!
# Noncrossing matchings of coloured points

Points on a line are coloured, and they are to be joined in pairs by arcs above the line that do
not cross, where an arc may only join two points of one colour.

## Main definitions

* `Published.Combinatorics.IsColouredMatching c p`: the noncrossing partition `p` is such a matching
  of the points with colours `c`.
-/

namespace Published.Combinatorics

/-- A noncrossing partition of `n` coloured points is a coloured matching when each point shares its
block with exactly one other point, its partner, and partners have the same colour. Here `c i` is
the colour of the point `i`.

See more: standard textbooks
Convention: a matching is given as the partition of the points into its pairs. -/
def IsColouredMatching {n : ℕ} {κ : Type*} (c : Fin n → κ) (p : NoncrossingPartition n) : Prop :=
  (∀ i, ∃! j, j ≠ i ∧ p.1 i j) ∧ ∀ i j, p.1 i j → c i = c j

end Published.Combinatorics
