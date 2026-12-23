import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Fintype.Sets

/-!
# Standard tableaux of a finite set of cells

A cell is a pair `(i, j)` of natural numbers, in row `i` and column `j`; the rows go down and the
columns go to the right, both counted from `0`. A filling of a finite set `D` of cells, such as a
Young diagram or a skew diagram, gives its `m` cells the numbers `0, …, m - 1`, each once.

## Main definitions

* `Published.Young.content c`: the content `j - i` of the cell `c = (i, j)`.
* `Published.Young.IsRowStandard t`, `Published.Young.IsColumnStandard t`: the numbers of the
  filling `t` increase along each row, or down each column.
* `Published.Young.IsStandard t`: the numbers increase along each row and down each column.
* `Published.Young.StandardTableau D m`: the standard tableaux of shape `D` with `m` cells.
-/

namespace Published.Young

/-- The content of the cell `c = (i, j)`, in row `i` and column `j`: the integer `j - i`.

See more: morton-samuelson-homflypt-skein-algebra p.8
See more: crampe-d-andecy-fused-braids-centralisers p.29
Convention: rows and columns are counted from 0, which does not change the difference. -/
def content (c : ℕ × ℕ) : ℤ :=
  (c.2 : ℤ) - c.1

variable {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- A filling `t` of a finite set `D` of cells by the numbers `0, …, m - 1`, each used once, is
row-standard if its numbers increase from left to right along each row.

See more: standard textbooks
Convention: the numbers of the cells start at 0. -/
def IsRowStandard (t : D ≃ Fin m) : Prop :=
  ∀ c d : D, c.1.1 = d.1.1 → c.1.2 < d.1.2 → t c < t d

/-- A filling `t` of a finite set `D` of cells by the numbers `0, …, m - 1`, each used once, is
column-standard if its numbers increase from top to bottom down each column.

See more: standard textbooks
Convention: the numbers of the cells start at 0. -/
def IsColumnStandard (t : D ≃ Fin m) : Prop :=
  ∀ c d : D, c.1.2 = d.1.2 → c.1.1 < d.1.1 → t c < t d

/-- A filling `t` of a finite set `D` of cells by the numbers `0, …, m - 1`, each used once, is
standard if its numbers increase along each row and down each column.

See more: crampe-d-andecy-fused-braids-centralisers p.29
Convention: the numbers of the cells start at 0, and the shape may be any finite set of cells. -/
def IsStandard (t : D ≃ Fin m) : Prop :=
  IsRowStandard t ∧ IsColumnStandard t

instance (t : D ≃ Fin m) : Decidable (IsRowStandard t) :=
  inferInstanceAs (Decidable (∀ _ _, _))

instance (t : D ≃ Fin m) : Decidable (IsColumnStandard t) :=
  inferInstanceAs (Decidable (∀ _ _, _))

instance (t : D ≃ Fin m) : Decidable (IsStandard t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The standard tableaux of shape `D` with `m` cells: the standard fillings of `D` by the numbers
`0, …, m - 1`. There are none unless `D` has `m` cells.

See more: crampe-d-andecy-fused-braids-centralisers p.29
Convention: the numbers of the cells start at 0, and the shape may be any finite set of cells. -/
abbrev StandardTableau (D : Finset (ℕ × ℕ)) (m : ℕ) : Type :=
  {t : D ≃ Fin m // IsStandard t}

end Published.Young
