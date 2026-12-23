/-
The quotients of a series in noncommuting letters, and the space that they span.
-/
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# The Hankel space of a series in noncommuting letters

A formal series in noncommuting letters is given by the coefficient of every word. Its right
quotient by a word `w` keeps the words that end with `w` and takes this end away. The quotients of
a series span its Hankel space, the space of the columns of the Hankel matrix with the entries
`S (v w)`, and the letters act on this space. The series is rational exactly when its Hankel space
has finite dimension, and the action of the letters is then the smallest linear representation of
the series.

## Main definitions

* `Published2.WordSeries.rightQuotient S w`: the right quotient `S w⁻¹` of the series `S`.
* `Published2.WordSeries.hankelSpace K S`: the Hankel space of the series `S`.
* `Published2.WordSeries.letterAction K S a`: the action of the letter `a` on the Hankel space.
-/

namespace Published2.WordSeries

variable (K : Type*) {A M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]

/-- The **right quotient** `S w⁻¹` of a series `S` in noncommuting letters by a word `w`: the
series in which a word `v` has the coefficient that `v w` has in `S`.

Original citation: Berstel, Reutenauer, Noncommutative Rational Series with Applications.
See more: standard notion (Lauve and Reutenauer, Rational series in the free group and the Connes operator,
arXiv:1806.03540, §2, paragraph 'Hankel rank' before Theorem 2.1)
Convention: a series is the function that sends every word to its coefficient, and a word is the list of its letters; the end of a word is taken away, not the beginning. -/
def rightQuotient {M : Type*} (S : List A → M) (w : List A) : List A → M :=
  fun v => S (v ++ w)

/-- The **Hankel space** of a series `S` in noncommuting letters: the space spanned by the right
quotients `S w⁻¹` of `S` by all words `w`. These are the columns of the Hankel matrix of `S`, whose
entry at the words `v` and `w` is the coefficient of `v w`, so the dimension of the space is the
rank of this matrix.

Original citation: Berstel, Reutenauer, Noncommutative Rational Series with Applications.
See more: standard notion (Lauve, Reutenauer, Rational series in the free group and the Connes operator,
arXiv:1806.03540, §2, paragraph 'Hankel rank' before Theorem 2.1)
Convention: the coefficients lie in any module over a semiring, the usual case being the semiring itself. -/
def hankelSpace (S : List A → M) : Submodule K (List A → M) :=
  Submodule.span K (Set.range (rightQuotient S))

variable {K} in
/-- The Hankel space of a series contains the right quotients of its elements. -/
theorem rightQuotient_mem_hankelSpace {S f : List A → M} (hf : f ∈ hankelSpace K S) (w : List A) :
    rightQuotient f w ∈ hankelSpace K S := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨u, rfl⟩ := hf
    exact Submodule.subset_span ⟨w ++ u, funext fun v => congrArg S (List.append_assoc v w u).symm⟩
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul r f _ hf => exact Submodule.smul_mem _ r hf

/-- The **action of a letter** `a` on the Hankel space of a series `S`: the linear operator that
sends a series `f` to its right quotient `f a⁻¹`, in which a word `v` has the coefficient that
`v a` has in `f`. When the Hankel space has finite dimension, these operators are the smallest
linear representation of `S`: the product of the operators of the letters of a word `w`, in their
order, sends `S` to `S w⁻¹`, whose coefficient at the empty word is that of `w` in `S`.

Original citation: Berstel, Reutenauer, Noncommutative Rational Series with Applications.
See more: standard notion (Lauve, Reutenauer, Rational series in the free group and the Connes operator,
arXiv:1806.03540, §2, paragraph 'Hankel rank' before Theorem 2.1) -/
def letterAction (S : List A → M) (a : A) : hankelSpace K S →ₗ[K] hankelSpace K S where
  toFun f := ⟨rightQuotient f.1 [a], rightQuotient_mem_hankelSpace f.2 [a]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Published2.WordSeries
