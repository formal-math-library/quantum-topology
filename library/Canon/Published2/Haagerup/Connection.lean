/-
The biunitary connection of the Haagerup subfactor.
-/
import Canon.Lemmas.Links2.Paragroup.SimpleEdges
import Canon.Published2.Haagerup.Index
import Canon.Published2.Haagerup.Pair
import Canon.Published2.PrincipalGraphPair.Perron

/-!
# The connection of the Haagerup subfactor

A biunitary connection on the 4-partite graph of the Haagerup pair: two graphs without double edges,
so that a cell is given by its four corners.

## Main definitions

* `Published2.Haagerup.connection`: the connection.
-/

namespace Published2.Haagerup

open Paragroup

/-- The value of the connection on the cell with the even vertex `a` and the odd vertex `b` of the
principal graph as its upper corners and the odd vertex `c` and the even vertex `d` of the dual
principal graph as its lower corners. It is `0` where there is no cell.

The source calls the vertices `0`, `2`, `4`, `6`, `7`, `9` of the principal graph `∗`, `b`, `b_σ`,
`∗_σ`, `b_σ²`, `∗_σ²` and `1`, `3`, `5`, `8` are `a`, `c`, `a_σ`, `a_σ²`; the vertices `0`, `2`,
`4`, `5` of the dual principal graph are `1`, `2`, `4`, `3`, and `1`, `3`, `6`, `7` are `a`, `c`,
`a_σ`, `a_σ²`. -/
noncomputable def cellValue (a b : Fin 10) (c d : Fin 8) : ℂ :=
  let ρ : ℂ := (-√(index - 4) + √(8 - index) * Complex.I) / 2
  let τ : ℂ := (-√(index - 1) - √(5 - index) * Complex.I) / 2
  match a, b, c, d with
  | 0, 1, 1, 0 | 0, 1, 1, 2 | 2, 1, 1, 0 | 2, 3, 3, 5 | 2, 3, 3, 4 | 6, 5, 7, 4 | 9, 8, 6, 4 => 1
  | 2, 1, 1, 2 => -1 / (index - 1 : ℝ)
  | 2, 3, 3, 2 => 1 / (index - 1 : ℝ)
  | 2, 1, 3, 2 | 2, 3, 1, 2 => (√index * √(index - 2) / (index - 1) : ℝ)
  | 4, 3, 3, 2 => star ρ
  | 4, 3, 3, 5 => star τ
  | 7, 3, 3, 2 => ρ
  | 7, 3, 3, 5 => τ
  | 4, 3, 3, 4 | 7, 3, 3, 4 => (1 / √(index - 1) : ℝ)
  | 4, 5, 6, 4 | 7, 8, 7, 4 => (-1 / √(index - 1) : ℝ)
  | 4, 3, 6, 4 | 4, 5, 3, 4 | 7, 3, 7, 4 | 7, 8, 3, 4 => (√(index - 2) / √(index - 1) : ℝ)
  | _, _, _, _ => 0

/-- The **connection of the Haagerup subfactor** on the 4-partite graph of the Haagerup pair.

See more: asaeda-haagerup-exotic-subfactors p.29
Convention: the table of the source gives the values on the cells with upper left corner in `V₀`; the mirrored cells have the values given by renormalisation. -/
noncomputable def connection : pair.perronFourGraphs.Connection :=
  FourGraphs.Connection.renormalized fun a b c d _ _ _ _ => cellValue a b c d

end Published2.Haagerup
