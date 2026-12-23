import Canon.RingTheory.GradedCompletion
import Mathlib.LinearAlgebra.FreeAlgebra

/-!
# The coefficient of a word in a noncommutative formal power series

A formal power series in noncommuting variables is a formal sum `S = ∑ (S, w) w` over the words
`w` in the variables.  The scalar `(S, w)` is the coefficient of the word `w` in `S`; for a fixed
word it depends linearly on the series.

The algebra of these series is the graded completion of the free algebra for the grading by
degree, so that a series is the sum of its terms, and its term of degree `d` is a linear
combination of words of length `d`.

## Main definitions

* `Published.FormalSeries.wordCoeff R w`: the coefficient of `w`, as a linear functional.
-/

namespace Published.FormalSeries

/-- The coefficient `(S, w)` of the word `w` in a formal power series `S` in the noncommuting
variables `X`, as a linear functional of `S`: the coefficient with which `w` occurs in the term of
`S` whose degree is the length of `w`.  The other terms of `S` do not contain the word `w`.

See more: standard textbooks
Convention: the coefficients form any commutative semiring `R`; the algebra of series is the graded completion of `FreeAlgebra R X`, and for a finite set `X` of variables every family of scalars indexed by the words is the family of coefficients of one series. -/
noncomputable def wordCoeff (R : Type*) [CommSemiring R] {X : Type*} (w : FreeMonoid X) :
    GradedCompletion (FreeAlgebra.gradedPart R X) →ₗ[R] R :=
  (FreeAlgebra.basisFreeMonoid R X).coord w ∘ₗ
    GradedCompletion.component (FreeAlgebra.gradedPart R X) w.length

end Published.FormalSeries
