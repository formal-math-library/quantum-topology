import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Canon.Published2.AsaedaHaagerup.FourGraphs

/-!
# The connection of the Asaeda–Haagerup subfactor

The four graphs of the Asaeda–Haagerup subfactor have no multiple edges, so a cell is given by its
four corners. Asaeda and Haagerup list the values of a biunitary connection on the cells whose upper
left corner is an even vertex of the first graph; renormalisation gives the others.

## Main definitions

* `Published2.AsaedaHaagerup.connection`: the connection.
-/

namespace Published2.AsaedaHaagerup

open Paragroup

/-- The value of the connection on the cell with the even vertex `a` and the odd vertex `b` of the
first graph as its upper corners, and the odd vertex `c` and the even vertex `d` of the second graph
as its lower corners. It is `0` where there is no cell.

Vertices are numbered as in `fourGraphs`. So `0, 2, 4, 11, 13, 14, 6, 8, 10` are the rows
`∗, b, d, f, h, b̃, d̃, h̃, ∗̃` of the table, and `0, 2, 4, 10, 6, 8` are its columns `1, …, 6`. The table
has `b̃` and `h̃`, which are dual to each other, the other way round than the labels of the graph. -/
noncomputable def cellValue (a b : Fin 15) (c d : Fin 12) : ℝ :=
  match a, b, c, d with
  | 0, 1, 1, 0 | 0, 1, 1, 2 | 2, 1, 1, 0 | 2, 3, 3, 4 | 4, 3, 3, 2 | 4, 5, 5, 10 | 4, 5, 5, 6
  | 11, 5, 5, 4 | 11, 12, 7, 8 | 13, 12, 7, 6 | 13, 12, 7, 8 | 14, 12, 11, 6 | 14, 12, 9, 8
  | 6, 5, 5, 4 | 6, 5, 5, 10 | 8, 7, 7, 6 | 8, 9, 7, 8 | 10, 9, 9, 8 => 1
  | 11, 5, 5, 10 => -1
  | 2, 1, 1, 2 => -1 / (beta ^ 2 - 1)
  | 2, 3, 3, 2 => 1 / (beta ^ 2 - 1)
  | 2, 1, 3, 2 | 2, 3, 1, 2 => beta * √(beta ^ 2 - 2) / (beta ^ 2 - 1)
  | 4, 3, 3, 4 => -1 / (2 * beta ^ 2 - 1)
  | 4, 5, 5, 4 => 1 / (2 * beta ^ 2 - 1)
  | 4, 3, 5, 4 | 4, 5, 3, 4 => 2 * beta * √(beta ^ 2 - 1) / (2 * beta ^ 2 - 1)
  | 11, 5, 5, 6 => 1 / (beta ^ 2 - 2)
  | 11, 12, 7, 6 => -1 / (beta ^ 2 - 2)
  | 11, 5, 7, 6 | 11, 12, 5, 6 => √(beta ^ 2 + 1) / (beta ^ 2 - 2)
  | 6, 5, 5, 6 => -√(beta ^ 2 - 2) / √(2 * beta ^ 2 - 1)
  | 6, 7, 11, 6 => √(beta ^ 2 - 2) / √(2 * beta ^ 2 - 1)
  | 6, 5, 11, 6 | 6, 7, 5, 6 => √(beta ^ 2 + 1) / √(2 * beta ^ 2 - 1)
  | _, _, _, _ => 0

/-- The **Asaeda–Haagerup connection**, a biunitary connection on the four graphs of their subfactor.

See more: asaeda-haagerup-exotic-subfactors p.43
Convention: the table of the source gives the values on the cells with upper left corner in `V₀`; the mirrored cells have the values given by renormalisation. -/
noncomputable def connection : fourGraphs.Connection :=
  FourGraphs.Connection.renormalized fun a b c d _ _ _ _ => (cellValue a b c d : ℂ)

end Published2.AsaedaHaagerup
