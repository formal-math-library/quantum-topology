import Canon.Probability.Finite.Expectation
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.Covariance

open scoped ENNReal

namespace ProbabilityFiniteExpectationSanity

open PMF

variable {Ω : Type*} [Fintype Ω]

lemma sum_toReal_eq_one (P : PMF Ω) : ∑ ω, (P ω).toReal = 1 := by
  rw [← ENNReal.toReal_sum fun ω _ => P.apply_ne_top ω, ← tsum_fintype (L := .unconditional _),
    P.tsum_coe, ENNReal.toReal_one]

lemma toOuterMeasure_toReal (P : PMF Ω) (B : Set Ω) :
    (P.toOuterMeasure B).toReal = ∑ ω, B.indicator (fun ω => (P ω).toReal) ω := by
  have hfin : ∀ ω ∈ (Finset.univ : Finset Ω), B.indicator P ω ≠ ∞ := fun ω _ => by
    by_cases hω : ω ∈ B <;> simp [hω, P.apply_ne_top]
  rw [toOuterMeasure_apply_fintype, ENNReal.toReal_sum hfin]
  exact Finset.sum_congr rfl fun ω _ => by by_cases hω : ω ∈ B <;> simp [hω]

lemma bernoulliTrial_true_toReal (p : unitInterval) : (bernoulliTrial p true).toReal = p := by
  simp [bernoulliTrial]

lemma bernoulliTrial_false_toReal (p : unitInterval) :
    (bernoulliTrial p false).toReal = 1 - p := by
  simp [bernoulliTrial, unitInterval.coe_symm_eq]

/-- Test of `nt-def-expected-value` (Example 8.29): a random variable uniformly distributed on
`{1, …, m}` has expectation `(m + 1)/2`. Here `m = k + 1 ≥ 1` and the face `i + 1` sits at
`i : Fin m`.
Catalogue: nt-def-expected-value. -/
theorem expectation_uniform (k : ℕ) :
    (uniformOfFintype (Fin (k + 1))).expectation (fun i => (i : ℝ) + 1) =
      (((k + 1 : ℕ) : ℝ) + 1) / 2 := by
  have gauss : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((i : ℝ) + 1) = m * (m + 1) / 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  simp only [expectation, uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => (i : ℝ) + 1) (k + 1), gauss]
  have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  field_simp

/-- The indicator of success in a Bernoulli trial with success probability `p` has expectation
`p` (`E[1_A] = P[A]`).
Catalogue: nt-def-expected-value. -/
theorem expectation_bernoulliTrial (p : unitInterval) :
    (bernoulliTrial p).expectation (fun b => cond b 1 0) = p := by
  simp only [expectation, Fintype.sum_bool, cond_true, cond_false, bernoulliTrial_true_toReal,
    bernoulliTrial_false_toReal]
  ring

/-- Agreement of `nt-def-expected-value` with Mathlib: under any measurable structure with
measurable singletons, `E[X]` is the integral `∫ ω, X ω ∂P.toMeasure`.
Catalogue: nt-def-expected-value. -/
theorem expectation_eq_integral [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : PMF Ω)
    (X : Ω → ℝ) : P.expectation X = ∫ ω, X ω ∂P.toMeasure := by
  rw [PMF.integral_eq_sum]
  exact Finset.sum_congr rfl fun ω _ => by rw [smul_eq_mul, mul_comm]

/-- Test of `nt-def-variance` (Theorem 8.21): a `0/1`-valued random variable with
`P[X = 1] = p` has variance `p(1 - p)`.
Catalogue: nt-def-variance. -/
theorem variance_bernoulliTrial (p : unitInterval) :
    (bernoulliTrial p).variance (fun b => cond b 1 0) = p * (1 - p) := by
  simp only [variance, expectation, Fintype.sum_bool, cond_true, cond_false,
    bernoulliTrial_true_toReal, bernoulliTrial_false_toReal]
  ring

/-- Agreement of `nt-def-variance` with Mathlib: under any measurable structure with measurable
singletons, `Var[X]` is `ProbabilityTheory.variance X P.toMeasure`.
Catalogue: nt-def-variance. -/
theorem variance_eq_variance [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : PMF Ω)
    (X : Ω → ℝ) : P.variance X = ProbabilityTheory.variance X P.toMeasure := by
  rw [ProbabilityTheory.variance_eq_integral (measurable_of_finite X).aemeasurable]
  simp only [PMF.variance, expectation_eq_integral]

/-- `Cov[X, X] = Var[X]`.
Catalogue: nt-def-covariance. -/
theorem covariance_self (P : PMF Ω) (X : Ω → ℝ) : P.covariance X X = P.variance X := by
  have h1 := sum_toReal_eq_one P
  simp only [covariance, variance, expectation, Pi.mul_apply]
  generalize hμ : ∑ ω, X ω * (P ω).toReal = μ
  have hexp : ∑ ω, (X ω - μ) ^ 2 * (P ω).toReal = ∑ ω, (X ω * X ω * (P ω).toReal -
      2 * μ * (X ω * (P ω).toReal) + μ ^ 2 * (P ω).toReal) :=
    Finset.sum_congr rfl fun ω _ => by ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hμ, h1]
  ring

/-- Agreement of `nt-def-covariance` with Mathlib: under any measurable structure with
measurable singletons, Shoup's `E[XY] - E[X] E[Y]` is Mathlib's centred covariance
`ProbabilityTheory.covariance X Y P.toMeasure`.
Catalogue: nt-def-covariance. -/
theorem covariance_eq_covariance [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (P : PMF Ω)
    (X Y : Ω → ℝ) : P.covariance X Y = ProbabilityTheory.covariance X Y P.toMeasure := by
  rw [ProbabilityTheory.covariance_eq_sub MeasureTheory.MemLp.of_discrete
    MeasureTheory.MemLp.of_discrete]
  simp only [PMF.covariance, expectation_eq_integral]

/-- Characterisation of `nt-def-conditional-expectation-2` (eq. 8.23):
`E[X | B] = P[B]⁻¹ Σ_{ω ∈ B} X(ω) P(ω)`.
Catalogue: nt-def-conditional-expectation-2. -/
theorem condExpectation_eq (P : PMF Ω) (B : Set Ω) (h : ∃ ω ∈ B, ω ∈ P.support)
    (X : Ω → ℝ) : P.condExpectation B h X =
      (P.toOuterMeasure B).toReal⁻¹ * ∑ ω, B.indicator (fun ω => X ω * (P ω).toReal) ω := by
  simp only [condExpectation, expectation, filter_apply, ← toOuterMeasure_apply,
    ENNReal.toReal_mul, ENNReal.toReal_inv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ => ?_
  by_cases hω : ω ∈ B
  · simp only [Set.indicator_of_mem hω]
    ring
  · simp [hω]

/-- A fair die, with face `i + 1` at index `i : Fin 6`. -/
noncomputable def die : PMF (Fin 6) := uniformOfFintype (Fin 6)

/-- The face shown by the die. -/
def face (i : Fin 6) : ℝ := (i : ℝ) + 1

/-- The event that the die roll is even. -/
def evenRoll : Set (Fin 6) := {i | Even ((i : ℕ) + 1)}

lemma evenRoll_meets_support : ∃ i ∈ evenRoll, i ∈ die.support :=
  ⟨1, by simp [evenRoll], by simp [die]⟩

lemma die_toReal (i : Fin 6) : (die i).toReal = 6⁻¹ := by
  simp [die]

/-- Test of `nt-def-conditional-expectation-2` (Example 8.30): the expected value of a die
roll given that the roll is even is `4`.
Catalogue: nt-def-conditional-expectation-2. -/
theorem condExpectation_die_even :
    die.condExpectation evenRoll evenRoll_meets_support face = 4 := by
  rw [condExpectation_eq, toOuterMeasure_toReal]
  simp only [Fin.sum_univ_six, Set.indicator_apply, evenRoll, Set.mem_ofPred_eq, die_toReal, face]
  norm_num [Nat.even_iff]

omit [Fintype Ω] in
/-- Characterisation of `nt-def-sample-mean` in its degenerate instance: the sample mean of a
non-empty family all of whose members are the same random variable `Y` is `Y`.
Catalogue: nt-def-sample-mean. -/
theorem sampleMean_const {ι : Type*} [Fintype ι] [Nonempty ι] (Y : Ω → ℝ) :
    ProbabilityTheory.sampleMean (fun _ : ι => Y) = Y := by
  funext ω
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ProbabilityTheory.sampleMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Characterisation of `nt-def-sample-mean`: if every member of a non-empty finite family has
expectation `μ`, the sample mean has expectation `μ`.
Catalogue: nt-def-sample-mean. -/
theorem expectation_sampleMean {ι : Type*} [Fintype ι] [Nonempty ι] (P : PMF Ω)
    (X : ι → Ω → ℝ) (μ : ℝ) (hX : ∀ i, P.expectation (X i) = μ) :
    P.expectation (ProbabilityTheory.sampleMean X) = μ := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hsum : P.expectation (ProbabilityTheory.sampleMean X) =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, P.expectation (X i) := by
    simp only [expectation, ProbabilityTheory.sampleMean, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun ω _ => by ring
  rw [hsum, Finset.sum_congr rfl fun i _ => hX i, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Sanity of `nt-con-bernstein-polynomial`: the Bernstein approximation of the constant
function `1` is the constant polynomial `1` (the binomial probabilities sum to `1`).
Catalogue: nt-con-bernstein-polynomial. -/
theorem bernsteinApproxPolynomial_one (n : ℕ) :
    bernsteinApproxPolynomial n (fun _ => 1) = 1 := by
  simp only [bernsteinApproxPolynomial, one_smul]
  exact bernsteinPolynomial.sum ℝ n

/-- Sanity of `nt-con-bernstein-polynomial` in its degenerate instance `n = 0`: the sample point
`k/n = 0/0` is `0` in `ℝ`, so the Bernstein approximation `B_{0,f}` is the constant polynomial
`f(0)`, the value decided in the module's docstring.
Catalogue: nt-con-bernstein-polynomial. -/
theorem bernsteinApproxPolynomial_zero (f : unitInterval → ℝ) :
    bernsteinApproxPolynomial 0 f = Polynomial.C (f 0) := by
  unfold bernsteinApproxPolynomial
  simp [bernsteinPolynomial, Polynomial.smul_eq_C_mul]

/-- Sanity of `nt-con-bernstein-polynomial`: for `n ≥ 1` the Bernstein approximation of the
identity `x ↦ x` on `[0, 1]` is the polynomial `T` (the binomial distribution with parameters
`n, x` has mean `n x`).
Catalogue: nt-con-bernstein-polynomial. -/
theorem bernsteinApproxPolynomial_id {n : ℕ} (hn : n ≠ 0) :
    bernsteinApproxPolynomial n (fun x => (x : ℝ)) = Polynomial.X := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have key : ∀ k ∈ Finset.range (n + 1),
      ((Set.projIcc (0 : ℝ) 1 zero_le_one ((k : ℝ) / n) : unitInterval) : ℝ) •
          bernsteinPolynomial ℝ n k = (n : ℝ)⁻¹ • (k • bernsteinPolynomial ℝ n k) := by
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Set.projIcc_of_mem _ ⟨by positivity, div_le_one_of_le₀ hkn (Nat.cast_nonneg n)⟩,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    exact div_eq_inv_mul _ _
  unfold bernsteinApproxPolynomial
  refine (Finset.sum_congr rfl key).trans ?_
  rw [← Finset.smul_sum, bernsteinPolynomial.sum_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hn', one_smul]

end ProbabilityFiniteExpectationSanity
