/-
The number of satisfying assignments of a formula.
-/
import Mathlib

/-!
# The number of satisfying assignments

Formulas in conjunctive normal form are those of the standard library of Lean: `Std.Sat.CNF α` has
the variables `α`, and `f.eval a` is the value of the formula `f` under the assignment
`a : α → Bool`.

## Main definition

* `Published3.satCount f`: the number of satisfying assignments of `f`, the problem `#SAT`.
-/

namespace Published3

/-- **`#SAT`**: the number of the assignments of truth values to the variables, which are the
elements of a finite type, that satisfy the formula `f` in conjunctive normal form.

See more: standard notion (Akmal and Williams, MAJORITY-3SAT (and related problems) in polynomial time,
arXiv:2107.02748, §1 (after Valiant, 1979)) -/
def satCount {α : Type*} [Fintype α] [DecidableEq α] (f : Std.Sat.CNF α) : ℕ :=
  Finset.card {a : α → Bool | f.eval a = true}

end Published3
