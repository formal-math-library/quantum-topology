import Canon.Published.Young.StandardTableau
import Mathlib.Logic.Equiv.Basic

/-!
# Adjacent standard tableaux

Exchanging two consecutive numbers in a standard tableau gives a filling that may fail to be
standard. If it is standard, the two tableaux are adjacent. The generators of the symmetric group,
or of its Hecke algebra, act in Young's seminormal form by mixing adjacent tableaux.

## Main definitions

* `Published.Young.IsAdjacent t u`: the standard tableau `u` arises from `t` by exchanging two
  consecutive numbers.
-/

namespace Published.Young

variable {D : Finset (ℕ × ℕ)} {m : ℕ}

/-- Two standard tableaux `t` and `u` of the same shape are *adjacent* if `u` arises from `t` by
exchanging two consecutive numbers: the cell with the number `i` in `t` has the number `i + 1` in
`u`, the cell with the number `i + 1` in `t` has the number `i` in `u`, and all other cells keep
their numbers.

See more: crampe-d-andecy-fused-braids-centralisers p.30
Convention: the numbers of the cells start at 0, and the shape may be any finite set of cells. -/
def IsAdjacent (t u : StandardTableau D m) : Prop :=
  ∃ i j : Fin m, (j : ℕ) = i + 1 ∧ u.1 = t.1.trans (Equiv.swap i j)

instance (t u : StandardTableau D m) : Decidable (IsAdjacent t u) :=
  inferInstanceAs (Decidable (∃ _, _))

end Published.Young
