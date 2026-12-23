/-
Right-negative monomials in q-characters.
-/
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Finsupp.Defs
import Mathlib.Order.Bounds.Defs

/-!
# Right-negative monomials

A monomial in the variables `Y_{i,a}^{±1}` is given by its exponents.  It is right-negative if on
each string of points `a q ^ l`, with `l ∈ ℤ`, its rightmost variables have negative exponents.

## Main definitions

* `Published2.QCharacter.IsRightNegative q m`: the monomial `m` is right-negative.
-/

namespace Published2.QCharacter

/-- A monomial `m ≠ 1` in the variables `Y_{i,a}^{±1}` is **right-negative** if, for every point `a`
and the greatest integer `L` for which a variable `Y_{i,a q ^ L}` occurs in `m`, all the variables
`Y_{j,a q ^ L}` that occur in `m` have negative exponents.

See more: hernandez-kirillov-reshetikhin-conjecture p.8
Convention: nothing is asked of a point `a` for which no `Y_{i,a q ^ l}` occurs in `m`; the points may lie in any group, in the source `ℂ^×`, and `q` is meant of infinite order. -/
def IsRightNegative {I G : Type*} [Group G] (q : G) (m : I × G →₀ ℤ) : Prop :=
  m ≠ 0 ∧ ∀ (a : G) (L : ℤ), IsGreatest {l : ℤ | ∃ i, m (i, a * q ^ l) ≠ 0} L →
    ∀ j, m (j, a * q ^ L) ≠ 0 → m (j, a * q ^ L) < 0

end Published2.QCharacter
