import Canon.RingTheory.FreeAlgebraExpLog
import Canon.Lemmas.RingTheory.GradedCompletion
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tests for the exponential and the logarithm of the completed free associative algebra

The bijection `FreeAlgebra.expLogEquiv A X` is given, degree by degree, by the exponential
series `∑ y ^ n / n!`, and its inverse by the logarithm series `∑ (-1) ^ (n - 1) y ^ n / n`;
any partial sum with enough terms gives the term of a given degree, since `y ^ n` has no term
of degree below `n`. They are the exponential and the logarithm of a graded completion, for the
completed free algebra. On a letter `x` they give `∑ x ^ d / d!` and
`∑ (-1) ^ (d - 1) x ^ d / d`. The exponential begins with `1 + y + y ^ 2 / 2`, the logarithm
with `(g - 1) - (g - 1) ^ 2 / 2`; the exponential turns sums of commuting series into products,
and for two different letters `log (exp x * exp x')` is not `x + x'`: its term of degree two
is `(x x' - x' x) / 2`.
-/

namespace FreeAlgebra.ExpLogEquivSanity

open GradedCompletion

variable {A : Type*} [CommRing A] [Algebra ℚ A] {X : Type*}

/-! ### Agreement with the exponential and the logarithm of a graded completion -/

/-- The bijection is the exponential of the graded completion, on the series without constant
term. -/
theorem coe_expLogEquiv_eq_exp (y : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0) :
    (expLogEquiv A X ⟨y, hy⟩).1 = GradedCompletion.exp y :=
  expLogEquiv.expSeries_eq_exp y

/-- The inverse of the bijection is the logarithm of the graded completion, on the series with
constant term `1`. -/
theorem coe_expLogEquiv_symm_eq_log (g : GradedCompletion (gradedPart A X))
    (hg : component (gradedPart A X) 0 g = 1) :
    ((expLogEquiv A X).symm ⟨g, hg⟩).1 = GradedCompletion.log g :=
  expLogEquiv.logSeries_eq_log g

/-! ### The two series, degree by degree -/

/-- The exponential series: the term of degree `d` of `exp y` is the sum over `n ≤ d` of the
terms of degree `d` of `y ^ n / n!`. -/
theorem component_expLogEquiv (y : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0) (d : ℕ) :
    component (gradedPart A X) d (expLogEquiv A X ⟨y, hy⟩).1 =
      ∑ n ∈ Finset.range (d + 1),
        algebraMap ℚ A ((n.factorial : ℚ)⁻¹) • component (gradedPart A X) d (y ^ n) := by
  rw [coe_expLogEquiv_eq_exp, component_exp]

omit [Algebra ℚ A] in
/-- A power `y ^ n` of a series without constant term has no term of degree below `n`. -/
theorem component_pow_eq_zero (y : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0) {d n : ℕ} (h : d < n) :
    component (gradedPart A X) d (y ^ n) = 0 := by
  rw [component_apply, SubmonoidClass.coe_pow]
  exact coeff_pow_eq_zero_of_lt (constantCoeff_coe_of_component_zero hy) h

/-- The exponential series converges: every partial sum `∑ y ^ n / n!` over `n ≤ N` with
`N ≥ d` has the same term of degree `d`, the term of degree `d` of `exp y`. -/
theorem component_expLogEquiv_eq_sum_range (y : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0) {d N : ℕ} (h : d ≤ N) :
    component (gradedPart A X) d (expLogEquiv A X ⟨y, hy⟩).1 =
      ∑ n ∈ Finset.range (N + 1),
        algebraMap ℚ A ((n.factorial : ℚ)⁻¹) • component (gradedPart A X) d (y ^ n) := by
  rw [component_expLogEquiv]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun n _ hn => ?_
  rw [component_pow_eq_zero y hy (by simpa using hn), smul_zero]

/-- The logarithm series: the term of degree `d` of `log g` is the sum over `1 ≤ n ≤ d` of the
terms of degree `d` of `(-1) ^ (n - 1) (g - 1) ^ n / n`, written with `n = k + 1`. -/
theorem component_expLogEquiv_symm (g : GradedCompletion (gradedPart A X))
    (hg : component (gradedPart A X) 0 g = 1) (d : ℕ) :
    component (gradedPart A X) d ((expLogEquiv A X).symm ⟨g, hg⟩).1 =
      ∑ k ∈ Finset.range d,
        algebraMap ℚ A ((-1) ^ k / (k + 1)) •
          component (gradedPart A X) d ((g - 1) ^ (k + 1)) := by
  rw [coe_expLogEquiv_symm_eq_log, component_log]

/-- The two identities `log (exp y) = y` and `exp (log g) = g`, for `y` with constant term `0`
and `g` with constant term `1`, read with the logarithm and the exponential of the graded
completion: the logarithm of the value of the bijection at `y` is `y`, and the exponential of
the value of its inverse at `g` is `g`. -/
theorem log_expLogEquiv_and_exp_expLogEquiv_symm (y g : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0) (hg : component (gradedPart A X) 0 g = 1) :
    GradedCompletion.log (expLogEquiv A X ⟨y, hy⟩).1 = y ∧
      GradedCompletion.exp ((expLogEquiv A X).symm ⟨g, hg⟩).1 = g :=
  ⟨by rw [coe_expLogEquiv_eq_exp, log_exp hy], by rw [coe_expLogEquiv_symm_eq_log, exp_log hg]⟩

/-! ### Values -/

/-- The exponential of `0` is `1`. -/
theorem expLogEquiv_zero
    (h0 : component (gradedPart A X) 0 (0 : GradedCompletion (gradedPart A X)) = 0) :
    (expLogEquiv A X ⟨0, h0⟩).1 = 1 := by
  rw [coe_expLogEquiv_eq_exp, exp_zero]

/-- The logarithm of `1` is `0`. -/
theorem expLogEquiv_symm_one
    (h1 : component (gradedPart A X) 0 (1 : GradedCompletion (gradedPart A X)) = 1) :
    ((expLogEquiv A X).symm ⟨1, h1⟩).1 = 0 := by
  rw [coe_expLogEquiv_symm_eq_log, log_one]

/-- The exponential of a letter `x` is the series `∑ x ^ d / d!`. -/
theorem component_expLogEquiv_ι (x : X) (y : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0)
    (hyx : (y : PowerSeries (FreeAlgebra A X)) = PowerSeries.monomial 1 (ι A x)) (d : ℕ) :
    component (gradedPart A X) d (expLogEquiv A X ⟨y, hy⟩).1 =
      algebraMap ℚ A ((d.factorial : ℚ)⁻¹) • ι A x ^ d := by
  have hx : ι A x ∈ gradedPart A X 1 := by
    rw [gradedPart, pow_one]
    exact Submodule.subset_span ⟨x, rfl⟩
  have hy' : y = ofHomogeneous (gradedPart A X) 1 ⟨ι A x, hx⟩ := Subtype.ext hyx
  subst hy'
  rw [coe_expLogEquiv_eq_exp]
  exact component_exp_ofHomogeneous_one _ d

/-- The logarithm of `1 + x`, for a letter `x`, is the series `∑ (-1) ^ (n - 1) x ^ n / n`:
its term of degree `d + 1` is `(-1) ^ d x ^ (d + 1) / (d + 1)`. -/
theorem component_expLogEquiv_symm_one_add_ι (x : X) (g : GradedCompletion (gradedPart A X))
    (hg : component (gradedPart A X) 0 g = 1)
    (hgx : (g : PowerSeries (FreeAlgebra A X)) = 1 + PowerSeries.monomial 1 (ι A x)) (d : ℕ) :
    component (gradedPart A X) (d + 1) ((expLogEquiv A X).symm ⟨g, hg⟩).1 =
      algebraMap ℚ A ((-1) ^ d / (d + 1)) • ι A x ^ (d + 1) := by
  have key : ∀ k : ℕ, component (gradedPart A X) (d + 1) ((g - 1) ^ (k + 1)) =
      if d = k then ι A x ^ (k + 1) else 0 := by
    intro k
    rw [component_apply, SubmonoidClass.coe_pow]
    change PowerSeries.coeff (d + 1) (((g : PowerSeries (FreeAlgebra A X)) - 1) ^ (k + 1)) = _
    rw [hgx, add_sub_cancel_left, monomial_one_pow, PowerSeries.coeff_monomial]
    simp
  rw [component_expLogEquiv_symm, Finset.sum_eq_single d]
  · rw [key, if_pos rfl]
  · intro k _ hk
    rw [key, if_neg (Ne.symm hk), smul_zero]
  · intro h
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h

/-! ### The terms of low degree -/

/-- The term of degree one of `exp y` is that of `y`: `exp y = 1 + y + ⋯`. -/
theorem component_one_expLogEquiv (y : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0) :
    component (gradedPart A X) 1 (expLogEquiv A X ⟨y, hy⟩).1 = component (gradedPart A X) 1 y := by
  rw [coe_expLogEquiv_eq_exp, component_one_exp]

/-- The term of degree two of `exp y` is that of `y + y ^ 2 / 2`. -/
theorem component_two_expLogEquiv (y : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0) :
    component (gradedPart A X) 2 (expLogEquiv A X ⟨y, hy⟩).1 =
      component (gradedPart A X) 2 y +
        algebraMap ℚ A 2⁻¹ • (component (gradedPart A X) 1 y * component (gradedPart A X) 1 y) := by
  rw [coe_expLogEquiv_eq_exp, component_two_exp hy]

/-- The term of degree one of `log g` is that of `g`: `log (1 + y) = y - ⋯`. -/
theorem component_one_expLogEquiv_symm (g : GradedCompletion (gradedPart A X))
    (hg : component (gradedPart A X) 0 g = 1) :
    component (gradedPart A X) 1 ((expLogEquiv A X).symm ⟨g, hg⟩).1 =
      component (gradedPart A X) 1 g := by
  rw [coe_expLogEquiv_symm_eq_log, component_one_log]

/-- The term of degree two of `log g` is that of `(g - 1) - (g - 1) ^ 2 / 2`. -/
theorem component_two_expLogEquiv_symm (g : GradedCompletion (gradedPart A X))
    (hg : component (gradedPart A X) 0 g = 1) :
    component (gradedPart A X) 2 ((expLogEquiv A X).symm ⟨g, hg⟩).1 =
      component (gradedPart A X) 2 g -
        algebraMap ℚ A 2⁻¹ • (component (gradedPart A X) 1 g * component (gradedPart A X) 1 g) := by
  rw [coe_expLogEquiv_symm_eq_log, component_two_log hg]

/-! ### Sums and products -/

/-- The exponential of a sum of two commuting series is the product of their exponentials. -/
theorem expLogEquiv_add (y z : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0) (hz : component (gradedPart A X) 0 z = 0)
    (hyz : component (gradedPart A X) 0 (y + z) = 0) (hc : Commute y z) :
    (expLogEquiv A X ⟨y + z, hyz⟩).1 =
      (expLogEquiv A X ⟨y, hy⟩).1 * (expLogEquiv A X ⟨z, hz⟩).1 := by
  rw [coe_expLogEquiv_eq_exp, coe_expLogEquiv_eq_exp, coe_expLogEquiv_eq_exp, exp_add hy hz hc]

/-- The beginning of the Campbell–Hausdorff series: the term of degree two of
`log (exp y * exp z)` is that of `y + z + (y z - z y) / 2`. -/
theorem component_two_symm_mul (y z : GradedCompletion (gradedPart A X))
    (hy : component (gradedPart A X) 0 y = 0) (hz : component (gradedPart A X) 0 z = 0)
    (h : component (gradedPart A X) 0
      ((expLogEquiv A X ⟨y, hy⟩).1 * (expLogEquiv A X ⟨z, hz⟩).1) = 1) :
    component (gradedPart A X) 2 ((expLogEquiv A X).symm
        ⟨(expLogEquiv A X ⟨y, hy⟩).1 * (expLogEquiv A X ⟨z, hz⟩).1, h⟩).1 =
      component (gradedPart A X) 2 y + component (gradedPart A X) 2 z +
        algebraMap ℚ A 2⁻¹ • (component (gradedPart A X) 1 y * component (gradedPart A X) 1 z -
          component (gradedPart A X) 1 z * component (gradedPart A X) 1 y) := by
  rw [coe_expLogEquiv_symm_eq_log]
  exact component_two_log_exp_mul_exp hy hz

/-- The exponential does not turn sums into products when the series do not commute: for two
different letters `x`, `x'` over the rational numbers, `log (exp x * exp x')` is not
`x + x'`. -/
theorem symm_mul_ne_add {x x' : X} (hx : x ≠ x') (y z : GradedCompletion (gradedPart ℚ X))
    (hy : component (gradedPart ℚ X) 0 y = 0) (hz : component (gradedPart ℚ X) 0 z = 0)
    (hyx : (y : PowerSeries (FreeAlgebra ℚ X)) = PowerSeries.monomial 1 (ι ℚ x))
    (hzx : (z : PowerSeries (FreeAlgebra ℚ X)) = PowerSeries.monomial 1 (ι ℚ x'))
    (h : component (gradedPart ℚ X) 0
      ((expLogEquiv ℚ X ⟨y, hy⟩).1 * (expLogEquiv ℚ X ⟨z, hz⟩).1) = 1) :
    ((expLogEquiv ℚ X).symm
      ⟨(expLogEquiv ℚ X ⟨y, hy⟩).1 * (expLogEquiv ℚ X ⟨z, hz⟩).1, h⟩).1 ≠ y + z := by
  intro hcon
  have h2 := congrArg (component (gradedPart ℚ X) 2) hcon
  have hy1 : component (gradedPart ℚ X) 1 y = ι ℚ x := by
    rw [component_apply, hyx, PowerSeries.coeff_monomial_same]
  have hz1 : component (gradedPart ℚ X) 1 z = ι ℚ x' := by
    rw [component_apply, hzx, PowerSeries.coeff_monomial_same]
  rw [component_two_symm_mul, map_add, hy1, hz1, add_eq_left] at h2
  have h3 : ι ℚ x * ι ℚ x' - ι ℚ x' * ι ℚ x = 0 := by
    have := congrArg (fun t => (2 : ℚ) • t) h2
    simpa [smul_smul] using this
  exact ι_mul_ι_ne hx (sub_eq_zero.1 h3)

end FreeAlgebra.ExpLogEquivSanity
