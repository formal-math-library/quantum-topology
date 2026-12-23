import Canon.Lemmas.Young.Standard

/-!
# Standard Young tableaux

A standard Young tableau with `n` cells fills the cells of a Young diagram with the numbers
`1, …, n`, so that the numbers grow along rows and down columns.

## Main definition

* `Published2.HeckeSeminormal.StandardTableau n μ`: the standard tableaux of shape `μ` with `n`
  cells.
-/

namespace Published2.HeckeSeminormal

/-- The **standard Young tableaux** of shape `μ` filled with the numbers `1, …, n`.  A tableau is
given by the sequence of the cells that contain `1`, `2`, …, `n`; the numbers grow along rows and
down columns.

See more: crampe-d-andecy-fused-braids-centralisers p.29
Convention: the cells are pairs of a row and a column, numbered from 0, and so are the entries; there are no tableaux if `μ` does not have `n` cells. -/
abbrev StandardTableau (n : ℕ) (μ : YoungDiagram) : Type :=
  {T : YoungDiagram.Std n // T.shape = μ}

noncomputable instance StandardTableau.fintype (n : ℕ) (μ : YoungDiagram) :
    Fintype (StandardTableau n μ) :=
  Fintype.ofFinite _

end Published2.HeckeSeminormal
