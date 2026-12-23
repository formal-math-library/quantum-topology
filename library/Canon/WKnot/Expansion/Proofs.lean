import Canon.WKnot.Expansion.Statements
import Canon.Lemmas.WKnot.Exponential
import Canon.Lemmas.WKnot.LogCompletion

/-!
# The expansion of long w-knots and the Alexander polynomial: proof

Theorem 3.26 of Bar-Natan and Dancso: the expansion of a long w-knot diagram is the
exponential of its self-linking number times the arrow minus the series of wheels of the
logarithm of its Alexander polynomial at `e ^ x`. The parts of the statement are proved in
`Canon.Lemmas.WKnot.Structure` (the space of arrow diagrams is a ring of power series in the
arrow and the wheels), `Canon.Lemmas.WKnot.ExpansionFormula` (formula (22) and what it
determines) and `Canon.Lemmas.WKnot.ReducedSpace` (the quotient in which formula (23) holds).
-/

namespace WKnot

open ArrowSpace ArrowSpace.Completion LongGaussDiagram

/-- **The universal finite type invariant of long w-knots is the Alexander polynomial**
(Bar-Natan–Dancso, Theorem 3.26, with formulas (22) and (23)): the space of arrow diagrams
is the ring of power series in the arrow and the wheels with at least two spokes, the
expansion of a diagram is the exponential of its self-linking number times the arrow minus
the series of wheels of the formal logarithm of its Alexander polynomial at `e ^ x`, it determines
and is determined by the self-linking number and the Alexander polynomial up to powers of
`t`, and in the reduced space it is the inverse of the Alexander polynomial at `e ^ x`.

Route: formula (22) is `WKnot.LongGaussDiagram.expansion_eq_exp`. The source applies its normalised
Euler operator to both sides of (22): its Claim 3.28, that this operator is one to one, is
`WKnot.eq_expRec` (the recursion `(k + 1) b (k + 1) = ∑ (j + 1) g (j + 1) b (k - j)` with `b 0 = 1`
has one solution), and its Proposition 3.29, the Euler operator of an exponential, is
`WKnot.ArrowSpace.Completion.coe_exp_apply` with `WKnot.succ_smul_expRec_succ`. Its Theorem 3.15,
cited for commutativity, is `WKnot.ArrowSpace.mul_comm'`, and in the form stated here
`WKnot.ArrowSpace.exists_algEquiv_mvPowerSeries`; that `w_1 = 0` is
`WKnot.ArrowSpace.wheelClass_one`. Its equation (21) at `e ^ x` is
`WKnot.LongGaussDiagram.eval₂_alexander`. Departures: the infinitesimal Alexander module of the
source, its interpretation map (Proposition 3.33, Lemma 3.35) and the computation of Lemma 3.36 are
not used, and the logarithmic derivative of the determinant is not written as a trace. Instead the
two sides of (22) are compared under the weight system `WKnot.ArrowSpace.weightSystem`, a sum over
the permutations of the arrows of a diagram in which a cycle of length `n` has weight `X (n - 1)`:
it respects 6T by `WKnot.wordWeight_sixTerm` (from `WKnot.cycleSum_headSlide`), it sends the wheels
to the variables (`WKnot.ArrowSpace.weightSystem_wheelClass`, from
`WKnot.sum_wordWeight_wheelWord`), and it is one to one (`WKnot.ArrowSpace.weightSystem_injective`)
because the arrow and the wheels generate (`WKnot.ArrowSpace.adjoin_arrowClass_wheelClass`, by
sliding tails). The weight of the term of degree `m` of the expansion is a sum over the ways of
giving a crossing to each of `m` slots
(`WKnot.LongGaussDiagram.factorial_smul_weightSystem_expansion`), which `WKnot.cable_formula`
evaluates by generating functions in variables of square zero (`WKnot.det_one_sub_mul_diagonal`,
`WKnot.det_one_add_cableSpanMatrix_mul_diagonal`); this gives
`WKnot.LongGaussDiagram.weightSystem_expansion_eq_expRec`. The clauses after formula (22), for which
the source gives no argument, are `WKnot.LongGaussDiagram.expansion_eq_iff` and
`WKnot.LongGaussDiagram.exists_expansion_sub_eq_arrow_mul_iff`, which use that a Laurent polynomial
is determined by its value at `e ^ x` (`WKnot.eval₂_exp_injective`) and that an element whose
weights are multiples of `X 0` is a multiple of the arrow
(`WKnot.ArrowSpace.Completion.exists_eq_arrow_mul`); formula (23) is
`WKnot.LongGaussDiagram.reduction_expansion_mul`, in the reduced space described by
`WKnot.ArrowSpace.Completion.exists_reduced_equiv`. The exponential of the statement,
`WKnot.ArrowSpace.Completion.exp`, is on the exponent of formula (22) the sum of the exponential
series in the topology of the completion (`WKnot.ArrowSpace.Completion.exp_eq_normedSpaceExp`), and
the substitution `LaurentPolynomial.expSubstB` is the evaluation at the unit `e ^ x` of the ring of
power series (`WKnot.expSubstB_eq_eval₂`); in these terms formula (22) is
`WKnot.LongGaussDiagram.expansion_eq_formalExp`. The logarithm of the statement is
`GradedCompletion.log` in the ring of rational power series, which is the graded completion of `ℚ`
along the powers of the unit ideal (`GradedCompletion.mem_top_pow`); on a series with constant
coefficient `1` it is Mathlib's `PowerSeries.logOf` (`GradedCompletion.coe_log_eq_logOf`), with
which formula (22) is proved; the value of `t ^ n * A(K)` at `e ^ x` has constant coefficient `1` by
`WKnot.LongGaussDiagram.eval₂_T_mul_alexander` and `WKnot.constantCoeff_zpow_exp_mul`. -/
theorem expansion_eq_exp_selfLinking_sub_log_alexander_proved :
    wheel 1 = 0 ∧
    (∃ Φ : MvPowerSeries ℕ ℚ ≃ₐ[ℚ] Completion,
      Φ (MvPowerSeries.X 0) = arrow ∧ (∀ k : ℕ, Φ (MvPowerSeries.X (k + 1)) = wheel (k + 2)) ∧
        ∀ (f : MvPowerSeries ℕ ℚ) (m : ℕ),
          (∀ d : ℕ →₀ ℕ, Finsupp.weight (fun i : ℕ => if i = 0 then 1 else i + 1) d = m →
            MvPowerSeries.coeff d f = 0) → Φ f m = 0) ∧
    (∀ K : LongGaussDiagram,
      (∀ n : ℤ,
        PowerSeries.constantCoeff
          (LaurentPolynomial.expSubstB (LaurentPolynomial.T n * K.alexander)) = 1 ∧
        ∃ g : GradedCompletion fun i : ℕ => (⊤ : Submodule ℚ ℚ) ^ i,
          (g : PowerSeries ℚ) =
            LaurentPolynomial.expSubstB (LaurentPolynomial.T n * K.alexander) ∧
          K.expansion = exp fun m => K.selfLinking • arrow m -
            PowerSeries.coeff m (GradedCompletion.log g : PowerSeries ℚ) • wheel m m) ∧
      ∀ K' : LongGaussDiagram,
        (K.expansion = K'.expansion ↔
          K.selfLinking = K'.selfLinking ∧
            ∃ n : ℤ, K'.alexander = LaurentPolynomial.T n * K.alexander) ∧
        ((∃ u : Completion, K.expansion - K'.expansion = arrow * u) ↔
          ∃ n : ℤ, K'.alexander = LaurentPolynomial.T n * K.alexander)) ∧
    ∃ e : Reduced ≃ₗ[ℚ] LinearMap.ker (PowerSeries.coeff (R := ℚ) 1),
      (∀ f : LinearMap.ker (PowerSeries.coeff (R := ℚ) 1),
        e (Reduced.mk fun m => PowerSeries.coeff m (f : PowerSeries ℚ) • wheel m m) = f) ∧
      ∀ K : LongGaussDiagram,
        PowerSeries.coeff 1 (LaurentPolynomial.expSubstB K.alexander) = 0 ∧
        (e (Reduced.mk K.expansion) : PowerSeries ℚ) *
          LaurentPolynomial.expSubstB K.alexander = 1 := by
  refine ⟨?_, exists_algEquiv_mvPowerSeries, fun K => ⟨fun n => ?_, fun K' =>
    ⟨K.expansion_eq_iff K', K.exists_expansion_sub_eq_arrow_mul_iff K'⟩⟩, ?_⟩
  · rw [wheel_eq_of, wheelClass_one, Completion.of_zero]
  · have hc : PowerSeries.constantCoeff
        (LaurentPolynomial.expSubstB (LaurentPolynomial.T n * K.alexander)) = 1 := by
      rw [expSubstB_eq_eval₂, eval₂_T_mul_alexander]
      exact constantCoeff_zpow_exp_mul n K.constantCoeff_alexanderExp
    refine ⟨hc, ⟨_, GradedCompletion.mem_top_pow _⟩, rfl, ?_⟩
    rw [GradedCompletion.coe_log_eq_logOf _ hc]
    exact K.expansion_eq_formalExp n
  · obtain ⟨e, he⟩ := exists_reduced_equiv
    refine ⟨e, fun f => Subtype.ext ?_, fun K => ⟨?_, ?_⟩⟩
    · exact (he (wheelSeries f)).trans (reduction_wheelSeries (LinearMap.mem_ker.1 f.2))
    · rw [expSubstB_eq_eval₂]
      exact K.coeff_one_alexanderExp
    · rw [he, expSubstB_eq_eval₂]
      exact K.reduction_expansion_mul

end WKnot
