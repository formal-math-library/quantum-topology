import Canon.Published.Young.StandardTableau
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Standard Young tableaux with a given number of cells

The standard Young tableaux with `n` cells, of all shapes, index the matrix units of the semisimple
Hecke algebra of type `A` on `n` strands. They are the paths from the empty diagram to the diagrams
with `n` cells in Young's lattice.

## Main definitions

* `Published.Young.TableauOfSize n`: the standard Young tableaux with `n` cells.
-/

namespace Published.Young

/-- A *standard Young tableau with `n` cells*: a Young diagram, its shape, together with a numbering
of the cells of this diagram by `0, …, n - 1` that increases along each row and down each column.

See more: blanchet-hecke-algebras-modular p.8
Convention: the numbers of the cells start at 0. -/
structure TableauOfSize (n : ℕ) where
  /-- The shape of the tableau. -/
  shape : YoungDiagram
  /-- The numbering of the cells of the shape. -/
  filling : StandardTableau shape.cells n

end Published.Young
