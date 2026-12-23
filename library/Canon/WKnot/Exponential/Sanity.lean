import Canon.WKnot.Exponential
import Canon.Lemmas.WKnot.Exponential
import Canon.WKnot.Expansion.Sanity

/-!
# Tests for the exponential of the graded completion of the space of arrow diagrams

Values: the exponential of `0`, the terms of degree at most two of an exponential, the
exponential of a multiple of the arrow, which is the reservoir of parallel arrows
`1 + a + a a / 2 + a a a / 3! + ⋯` of Bar-Natan and Dancso, and the expansions of the kinks.
Properties: on the elements without term of degree zero the exponential is the sum of the
series `∑ aⁿ / n!` in the topology of the completion, it is Mathlib's exponential of the
topological algebra, it turns sums into products, it is one to one, and its terms obey the
recursion of a logarithmic derivative. Formula (22) with its two exponentials, and the
cancellation of the exponential against the logarithm in the reduced space, which gives
formula (23). Link within the library: the exponential is the one of `GradedCompletion`.
Outside the domain: the unit.
-/

namespace WKnot.Exponential.Sanity

open ArrowSpace ArrowSpace.Completion LongGaussDiagram

/-! ### Values -/

/-- Value. The exponential of `0` is the unit. -/
theorem exp_zero : exp (0 : Completion) = 1 :=
  formalExp_zero

/-- Value. An exponential begins with the unit: its term of degree zero is the class of the
diagram without arrows. -/
theorem coe_exp_apply_zero (a : Completion) : (exp a 0 : ArrowSpace) = 1 := by
  rw [coe_formalExp_apply, zero_add, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, pow_zero, coe_one_apply, if_pos rfl]

/-- Value. The term of degree one of an exponential is the term of degree one of the
exponent: `exp a = 1 + a + ⋯`. -/
theorem exp_apply_one (a : Completion) : exp a 1 = a 1 := by
  refine Subtype.ext ?_
  rw [coe_formalExp_apply, Finset.sum_range_succ, Finset.sum_range_one, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul, one_smul, pow_zero, pow_one,
    coe_one_apply, if_neg one_ne_zero, zero_add]

/-- Value. The term of degree two of the exponential of an element `a` without term of degree
zero is that of `a + a ^ 2 / 2`. -/
theorem coe_exp_apply_two {a : Completion} (ha : a 0 = 0) :
    (exp a 2 : ArrowSpace) = a 2 + (2⁻¹ : ℚ) • ((a 1 : ArrowSpace) * (a 1 : ArrowSpace)) := by
  have h2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [coe_formalExp_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, inv_one, one_smul,
    one_smul, pow_zero, pow_one, pow_two, coe_one_apply, if_neg (by decide), zero_add,
    coe_mul_apply', h2, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, ha, Submodule.coe_zero, zero_mul, mul_zero, zero_add, add_zero,
    Nat.cast_ofNat]

/-- Value. The exponential of a multiple `c a` of the arrow is the reservoir of parallel
arrows `1 + c a + c ^ 2 a a / 2 + c ^ 3 a a a / 3! + ⋯`: its term of degree `m` is the row of
`m` arrows times `c ^ m / m!`. For `c = -1` the signs alternate. -/
theorem coe_exp_smul_arrow_apply (c : ℚ) (m : ℕ) :
    (exp (c • arrow) m : ArrowSpace) =
      (c ^ m / m.factorial) • ArrowSpace.of (Expansion.Sanity.rowDiagram m) := by
  have h0 : (c • arrow) 0 = 0 := by
    rw [Completion.smul_apply, Expansion.Sanity.arrow_apply_of_ne (by decide), smul_zero]
  rw [exp_eq_normedSpaceExp h0]
  exact Expansion.Sanity.coe_exp_smul_arrow_apply c m

/-- Value. The expansion of a positive kink is the exponential of the arrow: a positive
crossing is replaced by the reservoir `e ^ a`. -/
theorem expansion_posKink :
    (⟨[Sum.inl (0, 1), Sum.inr (0, 1)], by decide⟩ : LongGaussDiagram).expansion = exp arrow := by
  have h0 : arrow 0 = 0 := Expansion.Sanity.arrow_apply_of_ne (by decide)
  rw [exp_eq_normedSpaceExp h0]
  exact Expansion.Sanity.expansion_posKink

/-- Value. The expansion of a negative kink is the exponential of minus the arrow: a negative
crossing is replaced by the reservoir `e ^ (-a)`. -/
theorem expansion_negKink :
    (⟨[Sum.inl (0, -1), Sum.inr (0, -1)], by decide⟩ : LongGaussDiagram).expansion =
      exp (-arrow) := by
  have h0 : (-arrow) 0 = 0 := by
    rw [Completion.neg_apply, Expansion.Sanity.arrow_apply_of_ne (by decide), neg_zero]
  rw [exp_eq_normedSpaceExp h0]
  exact Expansion.Sanity.expansion_negKink

/-! ### Properties -/

/-- Property. On an element `a` without term of degree zero the exponential is the sum of the
series `∑ aⁿ / n!`, in the topology of the graded completion, in which a series converges
when its terms of each degree are eventually constant. -/
theorem hasSum_exp {a : Completion} (ha : a 0 = 0) :
    HasSum (fun n : ℕ => ((n.factorial : ℚ)⁻¹) • a ^ n) (exp a) :=
  hasSum_formalExp ha

/-- Link with Mathlib. On an element without term of degree zero the exponential is the
exponential `NormedSpace.exp` of the topological algebra. -/
theorem exp_eq_normedSpace_exp {a : Completion} (ha : a 0 = 0) : exp a = NormedSpace.exp a :=
  exp_eq_normedSpaceExp ha

/-- Property. The exponential of a sum is the product of the exponentials, the algebra of
arrow diagrams being commutative. -/
theorem exp_add {a b : Completion} (ha : a 0 = 0) (hb : b 0 = 0) :
    exp (a + b) = exp a * exp b :=
  formalExp_add ha hb

/-- Property. The exponentials of `a` and of `-a` are inverse to each other, as the second
Reidemeister move asks of the reservoirs `e ^ a` and `e ^ (-a)`. -/
theorem exp_mul_exp_neg {a : Completion} (ha : a 0 = 0) : exp a * exp (-a) = 1 :=
  formalExp_mul_formalExp_neg ha

/-- Property. The exponential of `n a` is the `n`-th power of the exponential of `a`. -/
theorem exp_nsmul {a : Completion} (ha : a 0 = 0) (n : ℕ) : exp (n • a) = exp a ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, formalExp_zero]
  | succ n ih =>
    have hn : (n • a) 0 = 0 := by
      rw [← Nat.cast_smul_eq_nsmul ℚ n a, Completion.smul_apply, ha, smul_zero]
    rw [succ_nsmul, formalExp_add hn ha, ih, pow_succ]

/-- Property. The exponential is one to one on the elements without term of degree zero. -/
theorem exp_injective {a b : Completion} (ha : a 0 = 0) (hb : b 0 = 0) (h : exp a = exp b) :
    a = b :=
  formalExp_injective ha hb h

/-- Property. The terms of the exponential of an element `a` without term of degree zero obey
the recursion of the logarithmic derivative: with the Euler operator `E`, which multiplies
the term of degree `m` by `m`, it reads `E (exp a) = E a * exp a`. -/
theorem succ_smul_coe_exp_apply_succ {a : Completion} (ha : a 0 = 0) (k : ℕ) :
    ((k : ℚ) + 1) • (exp a (k + 1) : ArrowSpace) =
      ∑ j ∈ Finset.range (k + 1),
        ((j : ℚ) + 1) • ((a (j + 1) : ArrowSpace) * (exp a (k - j) : ArrowSpace)) := by
  rw [exp_eq_normedSpaceExp ha, coe_exp_apply mul_comm' ha, succ_smul_expRec_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coe_exp_apply mul_comm' ha]

/-! ### Formulas (22) and (23) -/

/-- Formula (22) of Bar-Natan and Dancso, with its two exponentials: the expansion of a
diagram is the exponential of the self-linking number times the arrow, times the exponential
of minus the series of wheels of the logarithm of the Alexander polynomial at `e ^ x`. -/
theorem expansion_eq_exp_mul_exp (K : LongGaussDiagram) :
    K.expansion = exp (K.selfLinking • arrow) *
      exp (-Expansion.Sanity.wheelSeries
        (PowerSeries.logOf (LaurentPolynomial.expSubstB K.alexander))) := by
  have hc : PowerSeries.constantCoeff (LaurentPolynomial.expSubstB K.alexander) = 1 := by
    rw [expSubstB_eq_eval₂]
    exact K.constantCoeff_alexanderExp
  have h1 : (K.selfLinking • arrow) 0 = 0 := by
    rw [← Int.cast_smul_eq_zsmul ℚ K.selfLinking arrow, Completion.smul_apply,
      Expansion.Sanity.arrow_apply_of_ne (by decide), smul_zero]
  have h2 : (-Expansion.Sanity.wheelSeries
      (PowerSeries.logOf (LaurentPolynomial.expSubstB K.alexander))) 0 = 0 := by
    rw [Completion.neg_apply, Expansion.Sanity.wheelSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hc,
      zero_smul, neg_zero]
  have h := K.expansion_eq_formalExp 0
  rw [LaurentPolynomial.T_zero, one_mul, sub_eq_add_neg] at h
  rw [← formalExp_add h1 h2]
  exact h

/-- The cancellation of the exponential against the logarithm modulo `w_k w_l = w_{k + l}`
and `D_A = 0`: for a rational power series `f` with constant term `1` and without linear
term, the exponential of minus the series of wheels of `log f` has, in the reduced space,
the class of the series of wheels of the inverse of `f`. With formula (22) this is
formula (23). -/
theorem mk_exp_neg_wheelSeries_logOf {f : PowerSeries ℚ} (hf : PowerSeries.constantCoeff f = 1)
    (hf1 : PowerSeries.coeff 1 f = 0) :
    ∃ g : PowerSeries ℚ, g * f = 1 ∧
      Reduced.mk (exp (-Expansion.Sanity.wheelSeries (PowerSeries.logOf f))) =
        Reduced.mk (Expansion.Sanity.wheelSeries g) := by
  set a : Completion := -Expansion.Sanity.wheelSeries (PowerSeries.logOf f) with ha
  have ha0 : a 0 = 0 := by
    rw [ha, Completion.neg_apply, Expansion.Sanity.wheelSeries,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hf,
      zero_smul, neg_zero]
  refine ⟨reduction (exp a), ?_, ?_⟩
  · have hred : reduction (exp a) = PowerSeries.mk
        (expRec fun j => -PowerSeries.coeff j (PowerSeries.logOf f)) := by
      ext m
      rw [coeff_reduction, exp_eq_normedSpaceExp ha0, coe_exp_apply mul_comm' ha0,
        ← AlgHom.comp_apply, map_expRec, PowerSeries.coeff_mk]
      refine expRec_congr fun j _ _ => ?_
      have hj : (a j : ArrowSpace) =
          -(PowerSeries.coeff j (PowerSeries.logOf f) • wheelClass j) := by
        rw [ha, Completion.neg_apply, Submodule.coe_neg, Expansion.Sanity.wheelSeries,
          Submodule.coe_smul, coe_wheel_apply, if_pos rfl]
      rw [hj, map_neg, map_smul, AlgHom.comp_apply, smul_eq_mul]
      by_cases h1 : j = 1
      · subst h1
        rw [PowerSeries.coeff_one_logOf hf, hf1, zero_mul]
      · rw [wheelEval_weightSystem_wheelClass h1, mul_one]
    rw [hred]
    exact mk_expRec_neg_mul hf (PowerSeries.mul_derivative_logOf hf)
  · rw [← sub_eq_zero, ← map_sub]
    exact (Submodule.Quotient.mk_eq_zero _).2 (sub_wheelSeries_reduction_mem (exp a))

/-! ### The exponential of `GradedCompletion` -/

/-- Link within the library. The exponential is the exponential `GradedCompletion.exp` of the
graded completion of a graded algebra, for the algebra of arrow diagrams with its grading by
the number of arrows: the exponential of the sequence of the terms of `x` has the terms of
`GradedCompletion.exp x`. -/
theorem coe_exp_apply_eq_component_exp (x : GradedCompletion degreePart) (m : ℕ) :
    (exp (fun d => ⟨GradedCompletion.component degreePart d x,
      GradedCompletion.component_mem d x⟩) m : ArrowSpace) =
      GradedCompletion.component degreePart m (GradedCompletion.exp x) := by
  have h := congrArg (fun c : Completion => (c m : ArrowSpace)) (gradedEquiv_exp x)
  exact h.symm

/-! ### What the exponential is not -/

/-- Non-example. The exponential of the arrow is not `1 + a`: its term of degree two is half
the diagram of two parallel arrows. -/
theorem exp_arrow_ne_one_add : exp arrow ≠ 1 + arrow := by
  intro h
  have h2 := congrArg (fun c : Completion => (c 2 : ArrowSpace)) h
  have he := coe_exp_smul_arrow_apply 1 2
  rw [one_smul] at he
  simp only [he, Completion.add_apply, Submodule.coe_add, coe_one_apply, coe_arrow_apply] at h2
  norm_num at h2
  exact of_ne_zero _ h2

/-- Non-example. The exponential is not additive: the exponential of twice the arrow is not
twice the exponential of the arrow. -/
theorem exp_add_ne_add : exp (arrow + arrow) ≠ exp arrow + exp arrow := by
  intro h
  have h0 := congrArg (fun c : Completion => (c 0 : ArrowSpace)) h
  simp only [Completion.add_apply, Submodule.coe_add, coe_exp_apply_zero] at h0
  have h1 : (1 : ArrowSpace) ≠ 0 := by
    rw [one_eq_of (by decide)]
    exact of_ne_zero _
  exact h1 (by simpa using h0)

/-- Degenerate case. The unit has a term of degree zero, so it lies outside the domain of the
exponential; the finite sums give the unit. -/
theorem exp_one : exp (1 : Completion) = 1 := by
  refine Completion.ext fun m => Subtype.ext ?_
  rw [coe_formalExp_apply]
  simp only [one_pow, coe_one_apply]
  split_ifs with hm
  · subst hm
    simp
  · simp

end WKnot.Exponential.Sanity
