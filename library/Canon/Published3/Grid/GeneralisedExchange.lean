/-
The generalised exchange moves of grid diagrams.
-/
import Canon.Grid.Diagram
import Mathlib.Order.Interval.Set.Defs

/-!
# Generalised exchange moves

A generalised exchange move of a grid diagram makes two neighbouring blocks of columns change
places.  It keeps the link when a band of rows respects the second block and the rows outside the
band respect the first: a row respects a block if the block contains both of its decorations or
none.  The rows are pages arranged in a circle, so the band may run over the top edge of the diagram
and go on at the bottom.  When each of the two blocks is a single column, the move is a commutation.

## Main definitions

* `Published3.Grid.IsExchangeable G a b c t u`: the columns in `[a, b)` and the columns in `[b, c)`
  may change places, because of the band of rows that begins at `t` and ends below `u`.
* `Published3.Grid.IsGeneralisedExchange G G'`: `G'` arises from `G` by a generalised exchange
  move.
-/

namespace Published3.Grid

variable {n : ℕ}

/-- The columns in `[a, b)` and the columns in `[b, c)` of the grid diagram `G` may change places by
a generalised exchange move: each row of a band has both or none of its decorations in the columns
of `[b, c)`, and each other row has both or none of its decorations in the columns of `[a, b)`.  The
band goes up from the cut `t` between two rows to the cut `u`.  As the rows are pages arranged in a
circle, it runs over the top edge of the diagram and goes on at the bottom if `u < t`.

See more: lackenby-polynomial-reidemeister p.9
Convention: columns are numbered from the left and rows from the bottom, starting with 0; the numbers a, b, c are the places of the three cuts between columns (so many columns are to the left of the cut) and t, u those of the two cuts between rows; a block or the band may be empty; the source asks for t < u, here the band may also contain the place where the numbering of the pages begins. -/
def IsExchangeable (G : Grid.Diagram n) (a b c t u : ℕ) : Prop :=
  a ≤ b ∧ b ≤ c ∧ ∀ r : Fin n,
    if t ≤ (r : ℕ) ∧ (r : ℕ) < u ∨ u < t ∧ (t ≤ (r : ℕ) ∨ (r : ℕ) < u) then
      (G.O.symm r : ℕ) ∈ Set.Ico b c ↔ (G.X.symm r : ℕ) ∈ Set.Ico b c
    else (G.O.symm r : ℕ) ∈ Set.Ico a b ↔ (G.X.symm r : ℕ) ∈ Set.Ico a b

/-- The grid diagram `G'` arises from the grid diagram `G` by a generalised exchange move: two
neighbouring blocks of columns that may change places do so.  The column `i` of `G`, with its
decorations, becomes the column `τ i` of `G'`, and `τ` reverses the order of two columns exactly
when the left one belongs to the first block and the right one to the second.  So the order of the
columns within each block is kept.

See more: lackenby-polynomial-reidemeister p.9 -/
def IsGeneralisedExchange (G G' : Grid.Diagram n) : Prop :=
  ∃ a b c t u : ℕ, IsExchangeable G a b c t u ∧ ∃ τ : Equiv.Perm (Fin n),
    (∀ i j, i < j → (τ j < τ i ↔ (i : ℕ) ∈ Set.Ico a b ∧ (j : ℕ) ∈ Set.Ico b c)) ∧
      ∀ i, G'.O (τ i) = G.O i ∧ G'.X (τ i) = G.X i

end Published3.Grid
