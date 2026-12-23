/-
The choices of one decoration `O` on every component of the link of a grid diagram.
-/
import Canon.Grid.Diagram

/-!
# Choices of an `O` on every component

The grid complex of a diagram of grid number `n` has one variable for each of its `n` decorations
`O`.  To obtain an invariant of the link one chooses an `O` on each component and regards the
complex as a complex over the variables of the chosen ones, or sets these variables to zero.

## Main definitions

* `Published3.Grid.MarkingChoice G`: the choices of one `O` on each component of the link of `G`.
-/

namespace Published3.Grid

/-- A choice of one `O` on each component of the link drawn by the grid diagram `G`: for every
component, the column of an `O` that lies on it.

See more: most-combinatorial-link-floer p.4
See more: most-combinatorial-link-floer p.10
Convention: an `O` is named by its column; the source puts the chosen `O`s first in a numbering of all of them, which also numbers the components, and here the components are not numbered. -/
@[ext]
structure MarkingChoice {n : ℕ} (G : Grid.Diagram n) where
  /-- The column of the `O` that is chosen on each component. -/
  column : G.Component → Fin n
  /-- The chosen `O` of a component lies on it. -/
  comp_column : ∀ c, G.comp (column c) = c

end Published3.Grid
