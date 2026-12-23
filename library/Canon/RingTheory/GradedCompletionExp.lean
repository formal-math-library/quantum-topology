import Canon.RingTheory.GradedCompletion
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The exponential and the logarithm in a graded completion

For a graded algebra `A` over a commutative ring `R` containing the rational numbers, the usual
power series `exp x = ∑ x ^ n / n!` makes sense in the graded completion of `A` for every `x`
without a term of degree `0`: the term of degree `d` of `x ^ n` vanishes as soon as `n > d`, so
each degree receives finitely many contributions. In the same way the usual power series
`log g = ∑ (-1) ^ k (g - 1) ^ (k + 1) / (k + 1)` makes sense for every `g` whose term of degree
`0` is `1`.

## Main definitions

* `GradedCompletion.exp`: the exponential of an element of the graded completion.
* `GradedCompletion.log`: the logarithm of an element of the graded completion.
-/

open PowerSeries

namespace GradedCompletion

section Exp

variable {R A : Type*} [CommSemiring R] [Algebra ℚ R] [Semiring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The exponential `exp x = ∑ x ^ n / n!` of an element `x` of the graded completion, given
degree by degree: the term of degree `d` of `exp x` is the sum over `n ≤ d` of the term of degree
`d` of `x ^ n / n!`. When `x` has no term of degree `0`, the powers `x ^ n` with `n > d` have no
term of degree `d`, so that `exp x` is the sum of the whole series.

See more: cdm-vassiliev-book p.484
Convention: the series is meant for `x` without a term of degree `0`; for the other `x` the same finite sums give a value without meaning; the algebra may be noncommutative and need not have negatives. -/
noncomputable def exp (x : GradedCompletion 𝒜) : GradedCompletion 𝒜 :=
  ⟨PowerSeries.mk fun d => ∑ n ∈ Finset.range (d + 1),
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) • coeff d ((x : PowerSeries A) ^ n), fun d => by
    rw [coeff_mk]
    refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ ?_
    have h : ((x ^ n : GradedCompletion 𝒜) : PowerSeries A) = (x : PowerSeries A) ^ n :=
      SubmonoidClass.coe_pow x n
    exact h ▸ (x ^ n).2 d⟩

end Exp

section Log

variable {R A : Type*} [CommRing R] [Algebra ℚ R] [Ring A] [Algebra R A]
  {𝒜 : ℕ → Submodule R A} [SetLike.GradedMonoid 𝒜]

/-- The logarithm `log g = ∑ (-1) ^ k (g - 1) ^ (k + 1) / (k + 1)`, summed over `k ≥ 0`, of an
element `g` of the graded completion, given degree by degree: the term of degree `d` of `log g`
is the sum over `k < d` of the term of degree `d` of `(-1) ^ k (g - 1) ^ (k + 1) / (k + 1)`. When
the term of degree `0` of `g` is `1`, the powers of `g - 1` with exponent above `d` have no term
of degree `d`, so that `log g` is the sum of the whole series.

See more: cdm-vassiliev-book p.484
Convention: the series is meant for `g` whose term of degree `0` is `1`; for the other `g` the same finite sums give a value without meaning; the algebra may be noncommutative. -/
noncomputable def log (g : GradedCompletion 𝒜) : GradedCompletion 𝒜 :=
  ⟨PowerSeries.mk fun d => ∑ k ∈ Finset.range d,
      algebraMap ℚ R ((-1) ^ k / (k + 1)) • coeff d (((g : PowerSeries A) - 1) ^ (k + 1)),
    fun d => by
      rw [coeff_mk]
      refine Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
      have h : (((g - 1) ^ (k + 1) : GradedCompletion 𝒜) : PowerSeries A) =
          ((g : PowerSeries A) - 1) ^ (k + 1) := SubmonoidClass.coe_pow (g - 1) (k + 1)
      exact h ▸ ((g - 1) ^ (k + 1)).2 d⟩

end Log

end GradedCompletion
