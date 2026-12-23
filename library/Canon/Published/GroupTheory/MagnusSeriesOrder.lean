/-
The ordering of power series in non-commuting variables that orders the free groups.
-/
import Canon.Lemmas.GroupTheory.MagnusExpansion
import Mathlib.Data.List.Shortlex

/-!
# The ordering of power series in non-commuting variables

The ring of formal power series with integer coefficients in non-commuting variables `X_x`, for `x`
in a linearly ordered set `X`, is ordered by the first coefficient at which two series differ, the
monomials being listed by degree and, within one degree, lexicographically by subscript. The Magnus
expansion embeds the free group on `X` into the series of constant term `1`, on which this ordering
is invariant under multiplication from both sides; it makes the free group a bi-ordered group.

* `Published.GroupTheory.MagnusSeriesLT f g`: the series `f` precedes the series `g`.
-/

namespace Published.GroupTheory

/-- The strict order on formal power series with integer coefficients in non-commuting variables:
`f < g` when the two series differ, and the first monomial at which they do has the smaller
coefficient in `f`. A monomial of lower degree comes first, and two monomials of one degree are
compared lexicographically from the left, a smaller subscript coming first.

See more: clay-rolfsen-ordered-groups p.34
Convention: the variables are indexed by any linearly ordered set X, where the source numbers them; when X is infinite each degree has finitely many terms, but all degrees together may involve infinitely many variables. -/
def MagnusSeriesLT {X : Type*} [LinearOrder X]
    (f g : GradedCompletion (FreeAlgebra.gradedPart ℤ X)) : Prop :=
  ∃ w : List X,
    (∀ w' : List X, List.Shortlex (· < ·) w' w →
      FreeAlgebra.wordCoeff ℤ w' f = FreeAlgebra.wordCoeff ℤ w' g) ∧
    FreeAlgebra.wordCoeff ℤ w f < FreeAlgebra.wordCoeff ℤ w g

end Published.GroupTheory
