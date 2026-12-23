import Canon.RingTheory.GradedCompletionExp
import Canon.Lemmas.RingTheory.GradedCompletionLogExp
import Canon.Lemmas.RingTheory.GradedCompletionSeries

/-!
# The exponential and the logarithm of the completed free associative algebra

Over a commutative ring `A` containing the rational numbers, the completed free associative
algebra on a set `X` is the algebra of formal sums `y₀ + y₁ + y₂ + ⋯` in which `y_n` is a
noncommutative polynomial in the letters of `X`, homogeneous of degree `n`. The series without
constant term form the augmentation ideal `m_X`. The exponential series maps `m_X` to `1 + m_X`,
the logarithm series maps `1 + m_X` to `m_X`, and the two maps are inverse to each other.

## Main definitions

* `FreeAlgebra.expLogEquiv A X`: the exponential `m_X → 1 + m_X`, as a bijection whose inverse
  is the logarithm `1 + m_X → m_X`.

The two series are written out in `FreeAlgebra.expLogEquiv.expSeries` and
`FreeAlgebra.expLogEquiv.logSeries`; they agree with the exponential and the logarithm of a
graded completion, `GradedCompletion.exp` and `GradedCompletion.log`.
-/

namespace FreeAlgebra

namespace expLogEquiv

variable {A : Type*} [CommRing A] [Algebra ℚ A] {X : Type*}

/-- The exponential series `∑ y ^ n / n!`, over `n ≥ 0`, of a series `y` of the completed free
algebra, degree by degree: its term of degree `d` is the sum over `n ≤ d` of the terms of
degree `d` of `y ^ n / n!`. When `y` has no constant term, `y ^ n` has no term of degree below
`n`, and this is the sum of the whole series; the bijection uses it for these `y` only, and
for the other `y` the same finite sums are a value without meaning. -/
noncomputable def expSeries (y : GradedCompletion (gradedPart A X)) :
    GradedCompletion (gradedPart A X) :=
  ⟨PowerSeries.mk fun d => ∑ n ∈ Finset.range (d + 1),
      algebraMap ℚ A ((n.factorial : ℚ)⁻¹) •
        PowerSeries.coeff d ((y : PowerSeries (FreeAlgebra A X)) ^ n),
    GradedCompletion.mk_sum_smul_coeff_pow_mem y _ _⟩

/-- The logarithm series `∑ (-1) ^ (n - 1) (g - 1) ^ n / n`, over `n ≥ 1`, of a series `g` of
the completed free algebra, degree by degree: its term of degree `d` is the sum over
`1 ≤ n ≤ d` of the terms of degree `d` of `(-1) ^ (n - 1) (g - 1) ^ n / n`. When `g` has
constant term `1`, `(g - 1) ^ n` has no term of degree below `n`, and this is the sum of the
whole series; the bijection uses it for these `g` only, and for the other `g` the same finite
sums are a value without meaning. -/
noncomputable def logSeries (g : GradedCompletion (gradedPart A X)) :
    GradedCompletion (gradedPart A X) :=
  ⟨PowerSeries.mk fun d => ∑ n ∈ Finset.Icc 1 d,
      algebraMap ℚ A ((-1) ^ (n - 1) / n) •
        PowerSeries.coeff d (((g : PowerSeries (FreeAlgebra A X)) - 1) ^ n),
    GradedCompletion.mk_sum_smul_coeff_sub_one_pow_mem g _ _⟩

/-- The exponential series is the exponential of the graded completion. -/
theorem expSeries_eq_exp (y : GradedCompletion (gradedPart A X)) :
    expSeries y = GradedCompletion.exp y :=
  rfl

/-- The logarithm series is the logarithm of the graded completion. -/
theorem logSeries_eq_log (g : GradedCompletion (gradedPart A X)) :
    logSeries g = GradedCompletion.log g :=
  Subtype.ext (GradedCompletion.coe_log_eq_mk_sum_Icc g).symm

/-- The exponential of a series without constant term has constant term `1`. -/
theorem component_zero_expSeries
    (y : {y : GradedCompletion (gradedPart A X) //
      GradedCompletion.component (gradedPart A X) 0 y = 0}) :
    GradedCompletion.component (gradedPart A X) 0 (expSeries y.1) = 1 := by
  rw [expSeries_eq_exp, GradedCompletion.component_zero_exp]

/-- The logarithm of a series with constant term `1` has no constant term. -/
theorem component_zero_logSeries
    (g : {g : GradedCompletion (gradedPart A X) //
      GradedCompletion.component (gradedPart A X) 0 g = 1}) :
    GradedCompletion.component (gradedPart A X) 0 (logSeries g.1) = 0 := by
  rw [logSeries_eq_log, GradedCompletion.component_zero_log]

/-- The formal identity `log (exp y) = y`, for `y` without constant term. -/
theorem logSeries_expSeries
    (y : {y : GradedCompletion (gradedPart A X) //
      GradedCompletion.component (gradedPart A X) 0 y = 0}) :
    logSeries (expSeries y.1) = y.1 := by
  rw [logSeries_eq_log, expSeries_eq_exp, GradedCompletion.log_exp y.2]

/-- The formal identity `exp (log g) = g`, for `g` with constant term `1`. -/
theorem expSeries_logSeries
    (g : {g : GradedCompletion (gradedPart A X) //
      GradedCompletion.component (gradedPart A X) 0 g = 1}) :
    expSeries (logSeries g.1) = g.1 := by
  rw [logSeries_eq_log, expSeries_eq_exp, GradedCompletion.exp_log g.2]

end expLogEquiv

/-- The exponential and the logarithm of the completed free associative algebra on a set `X`
over a commutative ring `A` containing the rational numbers, as one bijection with its
inverse. The completed free algebra is the graded completion of `FreeAlgebra A X` for the
degree of words; `m_X` is the set of its elements `y` with constant term `0`, and `1 + m_X`
the set of its elements `g` with constant term `1`.

* The bijection is the exponential `exp : m_X → 1 + m_X`, `exp y = ∑ y ^ n / n!` over `n ≥ 0`.
* Its inverse is the logarithm `log : 1 + m_X → m_X`,
  `log g = ∑ (-1) ^ (n - 1) (g - 1) ^ n / n` over `n ≥ 1`, that is
  `log (1 + y) = ∑ (-1) ^ (n - 1) y ^ n / n`.

Both series are finite sums in every degree, since `y ^ n` has no term of degree below `n`,
and the two maps undo each other: `log (exp y) = y` and `exp (log (1 + y)) = 1 + y`.

See more: hazewinkel-formal-groups p.54
Convention: `m_X` is taken to be the set of all series with constant term `0`, which for infinite `X` is larger than the ideal generated by the letters; the rational numbers act on `A`-modules through the structure map `ℚ → A`. -/
noncomputable def expLogEquiv (A : Type*) [CommRing A] [Algebra ℚ A] (X : Type*) :
    {y : GradedCompletion (gradedPart A X) //
        GradedCompletion.component (gradedPart A X) 0 y = 0} ≃
      {g : GradedCompletion (gradedPart A X) //
        GradedCompletion.component (gradedPart A X) 0 g = 1} where
  toFun y := ⟨expLogEquiv.expSeries y.1, expLogEquiv.component_zero_expSeries y⟩
  invFun g := ⟨expLogEquiv.logSeries g.1, expLogEquiv.component_zero_logSeries g⟩
  left_inv y := Subtype.ext (expLogEquiv.logSeries_expSeries y)
  right_inv g := Subtype.ext (expLogEquiv.expSeries_logSeries g)

end FreeAlgebra
