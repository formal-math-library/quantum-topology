import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.QuantumGroup.Yangian.CommutativeRMatrixProperties
import Canon.Lemmas.QuantumGroup.Yangian.EvalPairSlTwo
import Canon.Lemmas.QuantumGroup.Yangian.TrivialModule
import Canon.QuantumGroup.Yangian.CommutativeRMatrix
import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# Tests of the commutative R-matrices of the Yangian

For two evaluation modules of the Yangian of `sl(2)` at `0`, with `ħ = 1` and `(l, c) = (2, 1)`,
`A(s)` is on each of the four lines a ratio of linear factors and `R^{0,±}` are quotients of Gamma
values; neither sign gives the other and `1` is neither.  The same functions serve the pair
`(4, T² + T⁻²)`, in which the exponents of `c(T)` move the point of expansion.  For every Cartan
datum and `ħ` off the real line the R-matrices exist and tend to `1` along the orbits of the step;
they are unique, solve the difference equation, commute and do not depend on the pair `(l, c)`.
For `B₂` the coefficient of `s⁻²` in `log A(s)` is `-l ħ²` times the dual of the invariant form.
-/

noncomputable section

open Filter Topology TensorProduct

namespace QuantumGroup.YangianCommutativeRMatrixSanity

open Yangian YangianEvalSlTwo YangianEvalPair
open scoped ModuleCat

/-- The coefficient of `u^(-p-1)` in `log ξ(u)` on the evaluation module at `0`. -/
theorem xiLogOp_eval (p : ℕ) : xiLogOp CartanDatum.slTwo 1 (Eval 1 0) 0 p =
    evalDiag 1 0 fun i => -GTL.geomSeq (-weightSign i) p :=
  sum_log_coeff p

/-- The coefficient of `s^(-m)` in `log A(s)` on the four lines. -/
theorem logStepCoeff_eval (m : ℕ) :
    logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 1) m =
      pairDiag fun j => pairLog j m := by
  have hs : ((1 : LaurentPolynomial ℤ)).coeff.support = {0} := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero]
  have h1 : ((1 : LaurentPolynomial ℤ)).coeff 0 = 1 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  rw [logStepCoeff, Fin.sum_univ_one, Fin.sum_univ_one, hs, Finset.sum_singleton, h1,
    show (fun j => pairLog j m) = ∑ p ∈ Finset.range m, ∑ q ∈ Finset.range (m - 1 - p),
      GTL.pairScalar 1 m p q • fun j : Fin 2 × Fin 2 =>
        -GTL.geomSeq (-weightSign j.1) p * -GTL.geomSeq (-weightSign j.2) q by
      funext j; simp [pairLog, GTL.pairCoeff, Finset.sum_apply]]
  simp only [map_sum, map_smul, xiLogOp_eval, map_evalDiag]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => congrArg (· • _) ?_
  simp only [GTL.pairScalar]
  push_cast
  ring

/-- The value of `A(s)` away from the integers. -/
theorem stepOperator_eval {w : ℂ} (hw : ∀ m : ℤ, w ≠ m) :
    stepOperator CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 1) w =
      pairDiag fun j => ratio j w := by
  rw [← one_add_value hw, stepOperator]
  congr 2
  funext n
  rw [show logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 1) =
    fun m => pairDiag fun j => pairLog j m from funext logStepCoeff_eval,
    ← QuantumAffine.map_expCoeff]
  refine congrArg _ (funext fun j => ?_)
  exact QuantumAffine.map_expCoeff (Pi.evalAlgHom ℂ (fun _ : Fin 2 × Fin 2 => ℂ) j) _ _

/-- Without the pairing `A(s)` is `1`. -/
theorem stepOperator_zero (w : ℂ) :
    stepOperator CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 0) w = 1 := by
  have h0 : logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 0) = 0 :=
    funext fun m => by simp [logStepCoeff]
  have e : (fun n => QuantumAffine.expCoeff (0 : ℕ → Module.End ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0)) (n + 1)) =
      fun _ => 0 := funext fun n => by
    have hz : (PowerSeries.mk fun m => if m = 0 then (0 : Module.End ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0))
        else (0 : ℕ → Module.End ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0)) m) = 0 := by ext1 m; simp
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [hz]
    rcases l with _ | l <;> simp
  rw [stepOperator, h0, e, RationalSeries.value]
  split_ifs <;> simp [RationalSeries.numerator, Polynomial.sum]

/-- The first two coefficients of `log A(s)`: `-h ⊗ h` and `2 h ⊗ h` on the line of two highest
weights. -/
theorem logStepCoeff_values :
    pairBasis.repr (logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 1) 2
        (pairBasis (0, 0))) (0, 0) = -1 ∧
      pairBasis.repr (logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 1) 3
        (pairBasis (0, 0))) (0, 0) = 2 := by
  simp only [logStepCoeff_eval, pairBasis_repr_pairDiag]
  norm_num [pairLog, GTL.pairCoeff, GTL.pairScalar, GTL.geomSeq, weightSign, Finset.sum_range_succ]

/-- For any `ħ`, `log ξ(u) = ħ u⁻¹ - ħ² u⁻² / 2 + …` on the highest weight of the evaluation
module at `0`. -/
theorem xiLogOp_topVector (ħ : ℂ) :
    xiLogOp CartanDatum.slTwo ħ (Eval ħ 0) 0 0 (topVector ħ 0) = ħ • topVector ħ 0 ∧
      xiLogOp CartanDatum.slTwo ħ (Eval ħ 0) 0 1 (topVector ħ 0) =
        (-ħ ^ 2 / 2) • topVector ħ 0 := by
  have h (r : ℕ) : xiOp CartanDatum.slTwo ħ (Eval ħ 0) 0 r (topVector ħ 0) =
      (0 : ℂ) ^ r • topVector ħ 0 := by
    rw [xiOp_eval, LinearMap.smul_apply]
    congr 1
    change Matrix.toLin' _ ![1, 0] = ![1, 0]
    ext i
    fin_cases i <;> simp
  constructor
  · simp [xiLogOp, h]
  · simp [xiLogOp, Finset.sum_range_succ, pow_two, PowerSeries.coeff_mul, h,
      Finset.Nat.antidiagonal_succ, smul_smul]
    ring_nf

/-- For any `ħ` the first two coefficients of `log A(s)` on two highest weights are `-ħ²` and
`2 ħ³`. -/
theorem logStepCoeff_topVector (ħ : ℂ) :
    logStepCoeff CartanDatum.slTwo ħ (Eval ħ 0) (Eval ħ 0) 2 (fun _ _ => 1) 2
        (topVector ħ 0 ⊗ₜ topVector ħ 0) = -ħ ^ 2 • (topVector ħ 0 ⊗ₜ topVector ħ 0) ∧
      logStepCoeff CartanDatum.slTwo ħ (Eval ħ 0) (Eval ħ 0) 2 (fun _ _ => 1) 3
        (topVector ħ 0 ⊗ₜ topVector ħ 0) = (2 * ħ ^ 3) • (topVector ħ 0 ⊗ₜ topVector ħ 0) := by
  obtain ⟨h0, h1⟩ := xiLogOp_topVector ħ
  have hs : (1 : LaurentPolynomial ℤ).coeff.support = {0} := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.support_single _ one_ne_zero]
  have hc : (1 : LaurentPolynomial ℤ).coeff 0 = 1 := by
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  simp only [logStepCoeff, Fin.sum_univ_one, hs, Finset.sum_singleton, hc]
  constructor
  · simp [Finset.sum_range_succ, h0, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    ring_nf
  · simp [Finset.sum_range_succ, h0, h1, TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
    rw [← TensorProduct.add_tmul, ← TensorProduct.add_tmul, ← add_smul, ← add_smul]
    ring_nf

/-- An exponent `-l` of `c(T)` cancels the shift `l ħ / 2`: for `c = T⁻²` and `l = 2` the pairing
is expanded at `s` itself, so its coefficient of `s⁻³` is `0` on the line of two highest weights,
while that of `s⁻²` is still `-1`. -/
theorem logStepCoeff_unshifted :
    pairBasis.repr (logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2
        (fun _ _ => LaurentPolynomial.T (-2)) 2 (pairBasis (0, 0))) (0, 0) = -1 ∧
      pairBasis.repr (logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2
        (fun _ _ => LaurentPolynomial.T (-2)) 3 (pairBasis (0, 0))) (0, 0) = 0 := by
  simp only [logStepCoeff, Fin.sum_univ_one, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
    Finsupp.support_single _ (one_ne_zero (α := ℤ)), Finset.sum_singleton, Finsupp.single_eq_same,
    xiLogOp_eval, map_evalDiag, ← map_smul, ← map_sum, pairBasis_repr_pairDiag]
  norm_num [Finset.sum_apply, GTL.geomSeq, weightSign, Finset.sum_range_succ]

/-- The finite products are diagonal. -/
theorem solutionProduct_eval (ε : Bool) {s : ℂ} (hs : ∀ m : ℤ, s ≠ m) (N : ℕ) :
    solutionProduct CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 1) ε s N =
      pairDiag fun j => ∏ n ∈ Finset.range N, factor ε j s n := by
  induction N with
  | zero =>
    simp only [solutionProduct, List.range_zero, List.map_nil, List.prod_nil, ite_self,
      Finset.range_zero, Finset.prod_empty]
    exact (map_one pairDiag).symm
  | succ N ih =>
    have hp : (fun j => ∏ n ∈ Finset.range (N + 1), factor ε j s n) =
        (fun j => ∏ n ∈ Finset.range N, factor ε j s n) * fun j => factor ε j s N :=
      funext fun j => Finset.prod_range_succ _ _
    rw [hp, map_mul, ← ih]
    cases ε
    · have hw : ∀ m : ℤ, s - ((N : ℂ) + 1) * (((2 : ℕ) : ℂ) * 1) ≠ m := fun m e =>
        hs (m + 2 * (N + 1)) (by push_cast at e ⊢; linear_combination e)
      simp only [solutionProduct, Bool.false_eq_true, if_false, List.range_succ, List.map_append,
        List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      rw [mul_one (stepOperator CartanDatum.slTwo 1 _ _ 2 (fun _ _ => 1) _), stepOperator_eval hw]
      simp [factor]
    · have hw : ∀ m : ℤ, s + (N : ℂ) * (((2 : ℕ) : ℂ) * 1) ≠ m := fun m e =>
        hs (m - 2 * N) (by push_cast at e ⊢; linear_combination e)
      have hu : pairDiag (fun j => ratio j (s + N * ((2 : ℕ) * 1))) *
          pairDiag (fun j => (ratio j (s + N * ((2 : ℕ) * 1)))⁻¹) = 1 := by
        rw [← map_mul, ← map_one pairDiag]
        exact congrArg _ (funext fun j => mul_inv_cancel₀ (ratio_ne_zero j hw))
      have hu' : pairDiag (fun j => (ratio j (s + N * ((2 : ℕ) * 1)))⁻¹) *
          pairDiag (fun j => ratio j (s + N * ((2 : ℕ) * 1))) = 1 := by
        rw [← map_mul, ← map_one pairDiag]
        exact congrArg _ (funext fun j => inv_mul_cancel₀ (ratio_ne_zero j hw))
      simp only [solutionProduct, if_true, List.range_succ, List.map_append, List.prod_append,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
      rw [mul_one (Ring.inverse _), stepOperator_eval hw,
        show pairDiag (fun j => ratio j (s + N * ((2 : ℕ) * 1))) =
          ((⟨_, _, hu, hu'⟩ : (Module.End ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0))ˣ) : Module.End ℂ _) from rfl,
        Ring.inverse_unit]
      simp [factor]

/-- The pair `(2, 1)` inverts the `T`-Cartan matrix `[2]_T` of `sl(2)`. -/
theorem isTCartanInverse_slTwo : CartanDatum.slTwo.IsTCartanInverse 2 (fun _ _ => 1) := by
  refine ⟨by norm_num, fun i k => ?_⟩
  fin_cases i; fin_cases k
  simp [show CartanDatum.slTwo.pairing 0 0 = 2 by decide]

/-- **Example.** The two R-matrices on the product of the evaluation modules. -/
theorem isCommutativeRMatrix_eval (ε : Bool) :
    IsCommutativeRMatrix CartanDatum.slTwo 1 2 (fun _ _ => 1) ε
      (fun s => pairDiag fun j => gammaRatio ε j s) where
  isTCartanInverse := isTCartanInverse_slTwo
  finiteDimensional := ⟨inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ)),
    inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ))⟩
  parameter_ne_zero := one_ne_zero
  meromorphic φ t := by
    intro s _
    obtain ⟨L, hL⟩ := exists_linearMap_coefficient φ t
    have e : (fun s => φ ((pairDiag fun j => gammaRatio ε j s) t)) =
        fun s => ∑ j, gammaRatio ε j s * L (fun i => if j = i then 1 else 0) := funext fun s => by
      rw [hL, LinearMap.pi_apply_eq_sum_univ L]
      rfl
    rw [e]
    exact MeromorphicAt.fun_sum fun j _ =>
      (meromorphicAt_gammaRatio ε j s).mul (MeromorphicAt.const _ s)
  tendsto_product := by
    filter_upwards [eventually_ne_intCast] with s hs φ t
    obtain ⟨L, hL⟩ := exists_linearMap_coefficient φ t
    simp only [solutionProduct_eval ε hs, hL]
    exact (L.continuous_of_finiteDimensional.tendsto _).comp
      (tendsto_pi_nhds.2 fun j => tendsto_prod_factor ε j hs)

/-- The unitarity of the source on the example: `R^{0,-}(s)` is the inverse of the flip of
`R^{0,+}(-s)`. -/
theorem gammaRatio_unitary (j : Fin 2 × Fin 2) (s : ℂ) :
    gammaRatio false j s = (gammaRatio true j.swap (-s))⁻¹ := by
  simp only [gammaRatio, Bool.false_eq_true, ↓reduceIte, inv_div, Prod.fst_swap, Prod.snd_swap]
  ring_nf

/-- The R-matrices are determined, at the line of two highest weights. -/
theorem eventually_eq_gammaRatio {ε : Bool}
    {R : ℂ → Module.End ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0)}
    (h : IsCommutativeRMatrix CartanDatum.slTwo 1 2 (fun _ _ => 1) ε R) :
    ∀ᶠ s in codiscrete ℂ,
      pairBasis.repr (R s (pairBasis (0, 0))) (0, 0) = gammaRatio ε (0, 0) s := by
  filter_upwards [h.tendsto_product, (isCommutativeRMatrix_eval ε).tendsto_product] with s hs hs'
  refine (tendsto_nhds_unique (hs (pairBasis.coord (0, 0)) (pairBasis (0, 0)))
    (hs' (pairBasis.coord (0, 0)) (pairBasis (0, 0)))).trans ?_
  exact pairBasis_repr_pairDiag _ _

/-- **Non-example.** `1` is not `R^{0,+}`, which vanishes at `-1` on two highest weights. -/
theorem not_isCommutativeRMatrix_one :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo 1 2 (fun _ _ => 1) true
      (fun _ : ℂ => (1 : Module.End ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0))) := fun h => by
  have h1 : Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] (-1)) (𝓝 0) :=
    (tendsto_gammaRatio_true).congr'
      ((eventually_nhdsNE (eventually_eq_gammaRatio h) (-1)).mono fun s e => by simpa using e.symm)
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)

/-- **Non-example.** `R^{0,-}` is not `R^{0,+}`. -/
theorem not_isCommutativeRMatrix_swap :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo 1 2 (fun _ _ => 1) true
      (fun s => pairDiag fun j => gammaRatio false j s) := fun h => by
  have h1 : Tendsto (gammaRatio false (0, 0)) (𝓝[≠] (-1)) (𝓝 0) :=
    (tendsto_gammaRatio_true).congr'
      ((eventually_nhdsNE (eventually_eq_gammaRatio h) (-1)).mono fun s e => by
        simpa [pairBasis_repr_pairDiag] using e.symm)
  exact gammaRatio_false_ne_zero (tendsto_nhds_unique tendsto_gammaRatio_false h1)

/-- The matrix `c = 0` inverts nothing: although every `A(s)`, and so every product, is then `1`,
`1` is no R-matrix for it. -/
theorem not_isCommutativeRMatrix_zero :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo 1 2 (fun _ _ => 0) true
      (fun _ : ℂ => (1 : Module.End ℂ (Eval 1 0 ⊗[ℂ] Eval 1 0))) := fun h => by
  have h1 := h.isTCartanInverse.2 0 0
  simp only [zero_mul, Finset.sum_const_zero, if_true] at h1
  have h2 : (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (-2) :=
    sub_eq_zero.1 h1.symm
  have h3 := congrArg AddMonoidAlgebra.coeff h2
  rw [LaurentPolynomial.T, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single] at h3
  exact absurd ((Finsupp.single_left_inj one_ne_zero).1 h3) (by norm_num)

/-- At `ħ = 0` the products are all `1`, and `1` is no R-matrix. -/
theorem not_isCommutativeRMatrix_parameter_zero :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo 0 2 (fun _ _ => 1) true
      (fun _ : ℂ => (1 : Module.End ℂ (Eval 0 0 ⊗[ℂ] Eval 0 0))) := fun h =>
  h.parameter_ne_zero rfl

/-- **The source's properties on the example.** The R-matrices of the pair `(2, 1)` exist, and the
equation they solve starts with `-l ħ² Ω / 2 · s⁻² = -h ⊗ h s⁻²`, followed by `2 h ⊗ h s⁻³`. -/
theorem isCommutativeRMatrix_eval_and_values :
    (∀ ε, IsCommutativeRMatrix CartanDatum.slTwo 1 2 (fun _ _ => 1) ε
        (fun s => pairDiag fun j => gammaRatio ε j s)) ∧
      pairBasis.repr (logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 1) 2
        (pairBasis (0, 0))) (0, 0) = -1 ∧
      pairBasis.repr (logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 2 (fun _ _ => 1) 3
        (pairBasis (0, 0))) (0, 0) = 2 :=
  ⟨isCommutativeRMatrix_eval, logStepCoeff_values⟩

/-- The two R-matrices of the example satisfy the unitarity of the source,
`R^{0,+}(-s) R^{0,-}_{21}(s) = 1`, wherever their values are not zero. -/
theorem isCommutativeRMatrix_eval_unitarity :
    (∀ ε, IsCommutativeRMatrix CartanDatum.slTwo 1 2 (fun _ _ => 1) ε
        (fun s => pairDiag fun j => gammaRatio ε j s)) ∧
      ∀ (j : Fin 2 × Fin 2) (s : ℂ), gammaRatio false j s = (gammaRatio true j.swap (-s))⁻¹ :=
  ⟨isCommutativeRMatrix_eval, gammaRatio_unitary⟩

/-- **Example with exponents in `c(T)`.** The pair `(4, T² + T⁻²)` gives the same R-matrices, and
the coefficient of `s⁻⁴` in its `log A(s)` is that of the expansions at `s + 1` and at `s + 3`;
expansions at `s + 2` twice would give `-25`. -/
theorem isCommutativeRMatrix_eval_double :
    (∀ ε, IsCommutativeRMatrix CartanDatum.slTwo 1 4
        (fun _ _ => LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) ε
        (fun s => pairDiag fun j => gammaRatio ε j s)) ∧
      pairBasis.repr (logStepCoeff CartanDatum.slTwo 1 (Eval 1 0) (Eval 1 0) 4
        (fun _ _ => LaurentPolynomial.T 2 + LaurentPolynomial.T (-2)) 4 (pairBasis (0, 0))) (0, 0) =
        -31 := by
  refine ⟨fun ε => ?_, ?_⟩
  · have e : (CartanDatum.multipleFactor 2 2 : LaurentPolynomial ℤ) =
        LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) := by
      rw [CartanDatum.multipleFactor, Finset.sum_range_succ, Finset.sum_range_one, add_comm]
      norm_num
    simpa [e] using (isCommutativeRMatrix_eval ε).of_multiple (k := 2) two_pos
  · have hc : (LaurentPolynomial.T 2 + LaurentPolynomial.T (-2) : LaurentPolynomial ℤ).coeff =
        Finsupp.single 2 1 + Finsupp.single (-2) 1 := by
      rw [LaurentPolynomial.T, LaurentPolynomial.T, AddMonoidAlgebra.coeff_add,
        AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    have hd : Disjoint (Finsupp.single (2 : ℤ) (1 : ℤ)).support
        (Finsupp.single (-2 : ℤ) (1 : ℤ)).support := by
      simp
    simp only [logStepCoeff, Fin.sum_univ_one, hc, Finsupp.support_add_eq hd,
      Finsupp.support_single _ (one_ne_zero (α := ℤ)), Finset.sum_union (Finset.disjoint_singleton.2
        (show (2 : ℤ) ≠ -2 by norm_num)), Finset.sum_singleton, Finsupp.add_apply,
      Finsupp.single_apply, xiLogOp_eval, map_evalDiag, ← map_smul, ← map_sum, ← map_add,
      pairBasis_repr_pairDiag]
    norm_num [Finset.sum_apply, Pi.add_apply, GTL.geomSeq, weightSign, Finset.sum_range_succ]

section General

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {ħ : ℂ} {V W : Type}
  [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V]
  [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W] [IsScalarTower ℂ (Yangian C ħ) W]
  {l l' : ℕ} {c c' : I → I → LaurentPolynomial ℤ} {ε ε' : Bool}
  {R R' : ℂ → Module.End ℂ (V ⊗[ℂ] W)}

/-- **Existence and normalisation.** For `ħ` off the real line both R-matrices exist for all
modules, and `R^{0,±}(s ± N l ħ) → 1`, as `R^{0,±}` is asymptotic to `1`. -/
theorem exists_isCommutativeRMatrix [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hħ : ħ.im ≠ 0) (hc : C.IsTCartanInverse l c) (ε : Bool) :
    ∃ R : ℂ → Module.End ℂ (V ⊗[ℂ] W), IsCommutativeRMatrix C ħ l c ε R ∧
      ∀ᶠ s in codiscrete ℂ, ∀ (φ : Module.Dual ℂ (V ⊗[ℂ] W)) (t : V ⊗[ℂ] W),
        Tendsto (fun N : ℕ => φ (R (s + N * ((if ε then 1 else -1) * (l * ħ))) t)) atTop
          (𝓝 (φ t)) := by
  have hω : ∀ t : ℝ, t ≤ 0 → GTL.stepShift ħ l ε ≠ t := fun t _ e => by
    have h' := congrArg Complex.im e
    cases ε <;> simp [GTL.stepShift, sgn, hħ, hc.1.ne'] at h'
  exact ⟨_, GTL.isCommutativeRMatrix_rMatrixOp hc hω, GTL.eventually_tendsto_one_rMatrixOp hω⟩

/-- **Uniqueness and independence of `(l, c)`.** Two R-matrices of one sign agree outside a
discrete set, whichever inverses of the `T`-Cartan matrix they are taken for. -/
theorem isCommutativeRMatrix_unique (h : IsCommutativeRMatrix C ħ l c ε R)
    (h' : IsCommutativeRMatrix C ħ l' c' ε R') : ∀ᶠ s in codiscrete ℂ, R s = R' s :=
  h.eventually_eq_of_two_inverses h'

/-- **The difference equation** `R(s + l ħ) = A(s) R(s)`, for both signs. -/
theorem isCommutativeRMatrix_add_step (h : IsCommutativeRMatrix C ħ l c ε R) :
    ∀ᶠ s in codiscrete ℂ, R (s + l * ħ) = stepOperator C ħ V W l c s * R s :=
  h.eventually_add_step

/-- **Commutativity**: the values of either sign commute with those of either sign. -/
theorem isCommutativeRMatrix_commute (h : IsCommutativeRMatrix C ħ l c ε R)
    (h' : IsCommutativeRMatrix C ħ l' c' ε' R') :
    ∀ᶠ s in codiscrete ℂ, ∀ᶠ s' in codiscrete ℂ, Commute (R s) (R' s') :=
  h.eventually_commute h'

end General

/-- **Example not simply laced.** For `B₂`, with symmetrisers `(1, 2)` and `l = 6`, the R-matrices
exist, and `log A(s)` starts with `-ħ² (6 ξ₀ ⊗ ξ₀ + 3 ξ₀ ⊗ ξ₁ + 3 ξ₁ ⊗ ξ₀ + 3 ξ₁ ⊗ ξ₁) s⁻²`, whose
matrix is `l` times the inverse of `(d_i a_{ij})`. -/
theorem isCommutativeRMatrix_B2 {ħ : ℂ} (hħ : ħ.im ≠ 0) {V W : Type}
    [AddCommGroup V] [Module ℂ V] [Module (Yangian CartanDatum.typeB2 ħ) V]
    [IsScalarTower ℂ (Yangian CartanDatum.typeB2 ħ) V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module (Yangian CartanDatum.typeB2 ħ) W]
    [IsScalarTower ℂ (Yangian CartanDatum.typeB2 ħ) W] [FiniteDimensional ℂ W] (ε : Bool) :
    ∃ c : Fin 2 → Fin 2 → LaurentPolynomial ℤ,
      (∃ R : ℂ → Module.End ℂ (V ⊗[ℂ] W), IsCommutativeRMatrix CartanDatum.typeB2 ħ 6 c ε R) ∧
      logStepCoeff CartanDatum.typeB2 ħ V W 6 c 2 = -(ħ ^ 2) • ∑ i, ∑ j,
        (![![6, 3], ![3, 3]] i j : ℂ) •
        TensorProduct.map (xiOp CartanDatum.typeB2 ħ V i 0) (xiOp CartanDatum.typeB2 ħ W j 0) := by
  let T := @LaurentPolynomial.T ℤ _
  let c : Fin 2 → Fin 2 → LaurentPolynomial ℤ := fun i j =>
    (T 2 + T 0 + T (-2)) * if i = 0 ∧ j = 0 then T 2 + T (-2) else T 0
  have hc : CartanDatum.typeB2.IsTCartanInverse 6 c := by
    refine ⟨by norm_num, fun i k => ?_⟩
    obtain ⟨h00, h01, h10, h11⟩ : CartanDatum.typeB2.pairing 0 0 = 2 ∧
        CartanDatum.typeB2.pairing 0 1 = -2 ∧ CartanDatum.typeB2.pairing 1 0 = -2 ∧
        CartanDatum.typeB2.pairing 1 1 = 4 := by decide
    fin_cases i <;> fin_cases k <;>
      simp only [c, T, Fin.sum_univ_two, h00, h01, h10, h11, Fin.zero_eta, Fin.mk_one, zero_ne_one,
        one_ne_zero, and_self, and_false, false_and, if_true, if_false, add_mul, mul_add, mul_sub,
        ← LaurentPolynomial.T_add] <;>
      norm_num <;> abel
  obtain ⟨R, hR, -⟩ := exists_isCommutativeRMatrix (V := V) (W := W) hħ hc ε
  refine ⟨c, ⟨R, hR⟩, ?_⟩
  have hT : ∀ (f : ℤ → Module.End ℂ (V ⊗[ℂ] W)) (n : ℤ), LaurentPolynomial.coeffSum f (T n) = f n :=
    fun f n => by
      simp only [T]
      rw [LaurentPolynomial.coeffSum, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
        Finsupp.sum_single_index] <;> simp
  have h2 : logStepCoeff CartanDatum.typeB2 ħ V W 6 c 2 = ∑ i, ∑ j,
      LaurentPolynomial.coeffSum (fun _ => -(ħ ^ 2) • TensorProduct.map
        (xiOp CartanDatum.typeB2 ħ V i 0) (xiOp CartanDatum.typeB2 ħ W j 0)) (c i j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [LaurentPolynomial.coeffSum_eq]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Finset.sum_range_succ, xiLogOp, TensorProduct.map_smul_left,
      TensorProduct.map_smul_right, smul_smul]
    ring_nf
  rw [h2]
  simp only [c, Fin.sum_univ_two, and_self, and_false, false_and, one_ne_zero, if_true, if_false,
    add_mul, mul_add, T, ← LaurentPolynomial.T_add, LaurentPolynomial.coeffSum_add]
  simp only [T] at hT
  simp only [hT]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  module

/-- **Non-example.** On an infinite sum of trivial lines every `A(s)`, and so every product, is `1`;
yet `1` is no R-matrix there, since the source's modules are finite-dimensional. -/
theorem not_isCommutativeRMatrix_infinite :
    ¬ IsCommutativeRMatrix CartanDatum.slTwo Complex.I 2 (fun _ _ => 1) true
      (fun _ : ℂ => (1 : Module.End ℂ ((ℕ →₀ (YangianTrivial.module 1 : Type)) ⊗[ℂ]
        (ℕ →₀ (YangianTrivial.module 1 : Type))))) := fun h => by
  have := h.finiteDimensional.1
  have : FiniteDimensional ℂ (ℕ →₀ ℂ) := Module.Finite.equiv (Finsupp.mapRange.linearEquiv
    ((YangianTrivial.moduleEquiv 1).symm.trans (LinearEquiv.funUnique (Fin 1) ℂ ℂ)))
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ))
  exact not_finite ℕ

/-- The R-matrices are those of finite-dimensional modules. -/
theorem finiteDimensional_of_isCommutativeRMatrix {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {ħ : ℂ} {V W : Type} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
    [IsScalarTower ℂ (Yangian C ħ) V] [AddCommGroup W] [Module ℂ W] [Module (Yangian C ħ) W]
    [IsScalarTower ℂ (Yangian C ħ) W] {l : ℕ} {c : I → I → LaurentPolynomial ℤ} {ε : Bool}
    {R : ℂ → Module.End ℂ (V ⊗[ℂ] W)} (h : IsCommutativeRMatrix C ħ l c ε R) :
    FiniteDimensional ℂ V ∧ FiniteDimensional ℂ W :=
  h.finiteDimensional

end QuantumGroup.YangianCommutativeRMatrixSanity

end
