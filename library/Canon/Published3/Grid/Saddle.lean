/-
Saddle moves of grid diagrams.
-/
import Canon.Grid.Diagram

/-!
# Saddle moves of grid diagrams

When two adjacent columns of a grid diagram exchange their `X`s, the two vertical segments of the
link that end there are cut and joined crosswise, so that an oriented band is added to the link.
This is a saddle move.  It changes the number of components by one: it merges two components, or it
splits one.

## Main definitions

* `Published3.Grid.IsSaddle G G'`: the grid diagram `G'` arises from `G` by a saddle move.
* `Published3.Grid.IsMerge G G'`: the grid diagram `G'` arises from `G` by a saddle move that merges
  two components.
-/

namespace Published3

namespace Grid

variable {n : ℕ}

/-- The grid diagram `G'` arises from the grid diagram `G` by a **saddle move**: two adjacent
columns `i` and `j` of `G`, with `i < j ≤ i + 1`, exchange their `X`s, and all other decorations
stay.  The link of `G'` is the link of `G` with an oriented band added between the vertical segments
of these columns.

See more: Baldwin, Lidman, Wong, Lagrangian cobordisms and Legendrian invariants in knot Floer homology,
arXiv:1907.09654, Section 3.1, Proposition 3.1 and proof, Case I; Sarkar, Grid diagrams and the
Ozsváth-Szabó tau-invariant, arXiv:1011.5265
Convention: the move exchanges the X's of two columns that are adjacent in the planar diagram; the same moves with the O's, or with two adjacent rows, are not counted. -/
def IsSaddle (G G' : Grid.Diagram n) : Prop :=
  G'.O = G.O ∧ ∃ i j : Fin n, i < j ∧ (j : ℕ) ≤ i + 1 ∧ G'.X = G.X * Equiv.swap i j

instance (G G' : Grid.Diagram n) : Decidable (IsSaddle G G') := by
  unfold IsSaddle; infer_instance

/-- The grid diagram `G'` arises from the grid diagram `G` by a **merge move**: a saddle move after
which the link has one component fewer.

Original citation: Ozsváth, Stipsicz, Szabó, Grid Homology for Knots and Links.
See more: Baldwin, Lidman, Wong, Lagrangian cobordisms and Legendrian invariants in knot Floer homology,
arXiv:1907.09654, Section 3.1, Proposition 3.1 and proof, Case I -/
def IsMerge (G G' : Grid.Diagram n) : Prop :=
  IsSaddle G G' ∧ Fintype.card G'.Component + 1 = Fintype.card G.Component

instance (G G' : Grid.Diagram n) : Decidable (IsMerge G G') := by
  unfold IsMerge; infer_instance

end Grid

end Published3
