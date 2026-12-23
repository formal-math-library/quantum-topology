import Canon.Probability.RandomMatrix.ExternalField.SpectralCurve.Sanity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Order.Partition.Finpartition
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.ComputeDegree

noncomputable section

open Polynomial Finset Filter Asymptotics MeasureTheory RandomMatrix

namespace RandomMatrix.ExternalFieldModel.Sanity

/-- The `1 × 1` model with `V(t) = t²/2 - t` and source `Λ̂ = 1`. -/
def model₁ : ExternalFieldModel 1 where
  source := 1
  source_isHermitian := Matrix.isHermitian_one
  numer := X - 1
  denom := 1
  denom_ne_zero := one_ne_zero
  numer_denom_coprime := isCoprime_one_right
  potential t := ((t ^ 2 / 2 - t : ℝ) : ℂ)
  hasDerivAt_potential t _ := by
    have h : HasDerivAt (fun s : ℝ => s ^ 2 / 2 - s) (t - 1) t :=
      (((hasDerivAt_pow 2 t).div_const 2).sub (hasDerivAt_id' t)).congr_deriv (by
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
        push_cast
        ring)
    simpa using h.ofReal_comp

/-- OUTSIDE THE SOURCE'S REGIME (`N ≥ 1`). The size-`0` model with `V(t) = Real.log t` (that is
`ln |t|` for `t ≠ 0`), so `V'(x) = 1/x` and `D = x`. -/
def modelD : ExternalFieldModel 0 where
  source := 0
  source_isHermitian := Matrix.isHermitian_zero
  numer := 1
  denom := X
  denom_ne_zero := X_ne_zero
  numer_denom_coprime := isCoprime_one_left
  potential t := (Real.log t : ℂ)
  hasDerivAt_potential t ht := by
    have ht' : t ≠ 0 := by simpa using ht
    simpa [one_div] using (Real.hasDerivAt_log ht').ofReal_comp

/-- Row 3 agreement: `setPartitions k` is the set of parts of Mathlib's
`Finpartition (univ : Finset (Fin k))`. -/
theorem setPartitions_eq_image_parts (k : ℕ) :
    setPartitions k =
      (univ : Finset (Finpartition (univ : Finset (Fin k)))).image Finpartition.parts := by
  ext ps
  simp only [setPartitions, mem_filter, mem_powerset, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨-, h0, hsup, hdisj⟩
    exact ⟨{ parts := ps
             supIndep := supIndep_iff_pairwiseDisjoint.2 fun a ha b hb hab => hdisj a ha b hb hab
             sup_parts := hsup
             bot_notMem := h0 }, rfl⟩
  · rintro ⟨P, rfl⟩
    exact ⟨fun B _ => mem_powerset.2 (subset_univ B), P.bot_notMem, P.sup_parts,
      fun a ha b hb hab => P.disjoint ha hb hab⟩

/-- The set partitions of the empty set: the empty partition only. -/
theorem setPartitions_zero : setPartitions 0 = {∅} := by decide

/-- The set partitions of a one-element set: the single block. -/
theorem setPartitions_one : setPartitions 1 = {{univ}} := by decide

/-- The set partitions of a two-element set: two singletons, or one block. -/
theorem setPartitions_two : setPartitions 2 = {{{0}, {1}}, {univ}} := by decide

/-- DEGENERATE. OUTSIDE THE SOURCE'S REGIME (`k ≥ 1`). The empty family has connected expectation
`1` (one term, the empty partition). -/
theorem connectedExpectation_zero {N : ℕ} (m : ExternalFieldModel N) :
    m.connectedExpectation (k := 0) Fin.elim0 = 1 := by
  simp [connectedExpectation, setPartitions_zero]

/-- The connected one-point function is the expectation. -/
theorem connectedExpectation_one {N : ℕ} (m : ExternalFieldModel N)
    (f : Fin 1 → Matrix (Fin N) (Fin N) ℂ → ℂ) :
    m.connectedExpectation f = m.expectation (f 0) := by
  simp [connectedExpectation, setPartitions_one]

/-- The connected two-point function is the covariance `⟨fg⟩ - ⟨f⟩⟨g⟩`. -/
theorem connectedExpectation_two {N : ℕ} (m : ExternalFieldModel N)
    (f : Fin 2 → Matrix (Fin N) (Fin N) ℂ → ℂ) :
    m.connectedExpectation f =
      m.expectation (fun M => f 0 M * f 1 M) - m.expectation (f 0) * m.expectation (f 1) := by
  have h1 : ({{0}, {1}} : Finset (Finset (Fin 2))).card = 2 := by decide
  rw [connectedExpectation, setPartitions_two,
    sum_pair (show ({{0}, {1}} : Finset (Finset (Fin 2))) ≠ {univ} by decide),
    prod_pair (show ({0} : Finset (Fin 2)) ≠ {1} by decide)]
  simp [h1, Fin.prod_univ_two]
  ring

/-- The weight of `model₁` is the Gaussian `exp(-t²/2 + 2t)` in the coordinate `t = M₁₁`. -/
theorem weight_model₁ (X : Fin 1 → Fin 1 → ℝ) :
    model₁.weight X = Complex.exp (((-1 / 2 : ℝ) : ℂ) * (X 0 0 : ℂ) ^ 2 + 2 * (X 0 0 : ℂ) + 0) := by
  have ht := (hermitianOfCoords X).2.trace_eq_sum_eigenvalues
  simp only [Matrix.trace_fin_one, Fin.sum_univ_one] at ht
  have he : (hermitianOfCoords X).2.eigenvalues 0 = X 0 0 := by
    have h00 : (hermitianOfCoords X).1 0 0 = (X 0 0 : ℂ) := by simp [hermitianOfCoords]
    exact (RCLike.ofReal_inj (K := ℂ)).mp (h00 ▸ ht).symm
  simp only [weight, model₁, Fin.sum_univ_one, Matrix.mul_one, Matrix.trace_fin_one, he]
  simp only [hermitianOfCoords, Matrix.of_apply, if_true]
  congr 1
  push_cast
  ring

/-- ORACLE. `Z = ∫_ℝ e^{-(t²/2 - t) + t} dt = √(2π) e²` for `model₁`. -/
theorem partitionFunction_model₁ :
    model₁.partitionFunction = (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) * Complex.exp 2 := by
  have e1 := (volume_preserving_funUnique (Fin 1) (Fin 1 → ℝ)).integral_comp'
    (fun v : Fin 1 → ℝ => Complex.exp (((-1 / 2 : ℝ) : ℂ) * (v 0 : ℂ) ^ 2 + 2 * (v 0 : ℂ) + 0))
  have e2 := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun t : ℝ => Complex.exp (((-1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 + 2 * (t : ℂ) + 0))
  simp only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero] at e1 e2
  rw [partitionFunction]
  simp_rw [weight_model₁]
  refine e1.trans (e2.trans ?_)
  rw [integral_cexp_quadratic (by norm_num)]
  congr 1
  · congr 1
    push_cast
    ring
  · congr 1
    push_cast
    ring

/-- The weight of the Gaussian model of size `1` is `exp(-t²/2)` in the coordinate `t = M₁₁`. -/
theorem weight_gaussian_one (X : Fin 1 → Fin 1 → ℝ) :
    (gaussian 1).weight X =
      Complex.exp (((-1 / 2 : ℝ) : ℂ) * (X 0 0 : ℂ) ^ 2 + 0 * (X 0 0 : ℂ) + 0) := by
  have ht := (hermitianOfCoords X).2.trace_eq_sum_eigenvalues
  simp only [Matrix.trace_fin_one, Fin.sum_univ_one] at ht
  have he : (hermitianOfCoords X).2.eigenvalues 0 = X 0 0 := by
    have h00 : (hermitianOfCoords X).1 0 0 = (X 0 0 : ℂ) := by simp [hermitianOfCoords]
    exact (RCLike.ofReal_inj (K := ℂ)).mp (h00 ▸ ht).symm
  simp only [weight, gaussian, Fin.sum_univ_one, Matrix.mul_zero, Matrix.trace_zero, he]
  congr 1
  push_cast
  ring

/-- ORACLE. `Z_Gauss = ∫_ℝ e^{-t²/2} dt = √(2π)` in size `1`. -/
theorem partitionFunction_gaussian_one :
    (gaussian 1).partitionFunction = (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
  have e1 := (volume_preserving_funUnique (Fin 1) (Fin 1 → ℝ)).integral_comp'
    (fun v : Fin 1 → ℝ => Complex.exp (((-1 / 2 : ℝ) : ℂ) * (v 0 : ℂ) ^ 2 + 0 * (v 0 : ℂ) + 0))
  have e2 := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp'
    (fun t : ℝ => Complex.exp (((-1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2 + 0 * (t : ℂ) + 0))
  simp only [MeasurableEquiv.funUnique_apply, Fin.default_eq_zero] at e1 e2
  rw [partitionFunction]
  simp_rw [weight_gaussian_one]
  refine e1.trans (e2.trans ?_)
  rw [integral_cexp_quadratic (by norm_num)]
  have h : (0 : ℂ) - 0 ^ 2 / (4 * ((-1 / 2 : ℝ) : ℂ)) = 0 := by ring
  rw [h, Complex.exp_zero, mul_one]
  congr 1
  push_cast
  ring

/-- The partition function of `model₁` does not vanish. -/
theorem partitionFunction_model₁_ne_zero : model₁.partitionFunction ≠ 0 := by
  rw [partitionFunction_model₁]
  refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h.1

/-- `⟨1⟩ = 1` in `model₁`. -/
theorem expectation_one_model₁ : model₁.expectation (fun _ => 1) = 1 := by
  rw [expectation]
  simpa [partitionFunction] using div_self partitionFunction_model₁_ne_zero

/-- DEGENERATE. OUTSIDE THE SOURCE'S REGIME (`N ≥ 1`). The model of size `0` integrates over the
one-point space `H_0`: `Z = 1`. -/
theorem partitionFunction_of_size_zero (m : ExternalFieldModel 0) : m.partitionFunction = 1 := by
  rw [partitionFunction, volume_pi, Measure.pi_of_empty, integral_dirac]
  simp [weight]

/-- DEGENERATE. OUTSIDE THE SOURCE'S REGIME (`N ≥ 1`). The free energy of the size-`0` model is
`0` (`Z = Z_Gauss = 1`). -/
theorem freeEnergy_of_size_zero (m : ExternalFieldModel 0) : m.freeEnergy = 0 := by
  simp [freeEnergy, partitionFunction_of_size_zero]

/-- ORACLE. `F = -ln(Z / Z_Gauss) = -ln(√(2π) e² / √(2π)) = -2` for `model₁`. -/
theorem freeEnergy_model₁ : model₁.freeEnergy = -2 := by
  have hne : (2 * Real.pi : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) h.1
  rw [freeEnergy, partitionFunction_model₁, partitionFunction_gaussian_one,
    mul_div_cancel_left₀ _ hne, Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le])]

/-- CHARACTERISATION. If every `Z_N / Z_Gauss,N ≠ 0`, a genus expansion of the free energies
`-ln(Z_N / Z_Gauss,N)` is a topological expansion. -/
theorem hasTopologicalExpansion_of_freeEnergy (ms : ∀ n, ExternalFieldModel n) (Fg : ℕ → ℂ)
    (hZ : ∀ n, (ms n).partitionFunction / (gaussian n).partitionFunction ≠ 0)
    (h : HasGenusExpansion (fun n => (ms n).freeEnergy) Fg) : HasTopologicalExpansion ms Fg :=
  ⟨_, h, Eventually.of_forall fun n => by rw [freeEnergy, neg_neg, Complex.exp_log (hZ n)]⟩

/-- CHARACTERISATION. `w̄_1(x) = N⁻¹ ⟨tr 1/(x - M)⟩` (the page's barred, bare function). -/
theorem correlator_one {N : ℕ} (m : ExternalFieldModel N) (x : ℂ) :
    m.correlator 1 (fun _ => x) = (N : ℂ)⁻¹ * m.expectation (resolventTrace x) := by
  rw [correlator, connectedExpectation_one]
  norm_num [zpow_neg_one]

/-- CHARACTERISATION.
`w̄_2(x_1, x_2) = ⟨tr 1/(x_1 - M) tr 1/(x_2 - M)⟩ - w̄_1(x_1) w̄_1(x_2) N²`. -/
theorem correlator_two {N : ℕ} (m : ExternalFieldModel N) (x₁ x₂ : ℂ) :
    m.correlator 2 ![x₁, x₂] =
      m.expectation (fun M => resolventTrace x₁ M * resolventTrace x₂ M) -
        m.expectation (resolventTrace x₁) * m.expectation (resolventTrace x₂) := by
  rw [correlator, connectedExpectation_two]
  simp

/-- The divided difference satisfies `(y - A) (p(y) - p(A))/(y - A) = p(y) - p(A)`. -/
theorem sub_mul_divDiff {N : ℕ} (p : ℂ[X]) (A : Matrix (Fin N) (Fin N) ℂ) (y : ℂ) :
    (y • 1 - A) * divDiff p A y = p.eval y • 1 - aeval A p := by
  have hc : Commute (y • (1 : Matrix (Fin N) (Fin N) ℂ)) A := (Commute.one_left A).smul_left y
  rw [divDiff, Finset.mul_sum]
  simp_rw [mul_smul_comm, hc.mul_geom_sum₂]
  simp only [smul_sub, Finset.sum_sub_distrib, aeval_eq_sum_range, eval_eq_sum_range,
    Finset.sum_smul, smul_pow, one_pow, smul_smul]

/-- DEGENERATE. The divided difference of a constant is `0`. -/
theorem divDiff_C {N : ℕ} (c : ℂ) (A : Matrix (Fin N) (Fin N) ℂ) (y : ℂ) :
    divDiff (C c) A y = 0 := by
  simp [divDiff]

/-- CHARACTERISATION. `(y - Λ̂) · (S(y) - S(Λ̂))/(y - Λ̂) = S(y)`, as `S(Λ̂) = 0`. -/
theorem sub_mul_sourceQuotient {N : ℕ} (m : ExternalFieldModel N) (y : ℂ) :
    (y • 1 - m.source) * m.sourceQuotient y = (minpoly ℂ m.source).eval y • 1 := by
  rw [sourceQuotient, sub_mul_divDiff, minpoly.aeval, sub_zero]

/-- For `Λ̂ = 1`, `S(y) = y - 1` and `(S(y) - S(Λ̂))/(y - Λ̂) = 1`. -/
theorem sourceQuotient_model₁ (y : ℂ) : model₁.sourceQuotient y = 1 := by
  have hd : (X - 1 : ℂ[X]).natDegree = 1 := by compute_degree!
  simp [sourceQuotient, divDiff, model₁, minpoly.one, hd, Finset.sum_range_succ, coeff_one]

/-- ORACLE. For `V'(x) = x - 1`, `(V'(x) - V'(M))/(x - M) = 1` for every `M`. -/
theorem potentialQuotient_model₁ (x : ℂ) (M : Matrix (Fin 1) (Fin 1) ℂ) :
    model₁.potentialQuotient x M = 1 := by
  have hq : C (eval x (X - 1 : ℂ[X])) * (1 : ℂ[X]) - C (eval x (1 : ℂ[X])) * (X - 1) = C x - X := by
    simp only [eval_sub, eval_X, eval_one, map_sub, map_one, mul_one, one_mul]
    ring
  have hd : (C x - X : ℂ[X]).natDegree = 1 := by compute_degree!
  have hdiv : divDiff (C x - X) M x = -1 := by
    simp [divDiff, hd, Finset.sum_range_succ]
  rw [potentialQuotient]
  dsimp only [model₁]
  rw [hq, hdiv]
  simp

/-- CHARACTERISATION. For a scalar source (`s = 1`) `ū_0(x, y) = w̄_1(x)`, constant in `y`. -/
theorem auxU_zero_model₁ (x y : ℂ) :
    model₁.auxU 0 x y Fin.elim0 = model₁.correlator 1 (fun _ => x) := by
  rw [auxU, correlator, connectedExpectation_one, connectedExpectation_one, sourceQuotient_model₁]
  simp only [Fin.cons_zero, Matrix.mul_one, Nat.cast_one, one_zpow, one_mul]
  rfl

/-- `P_0 = ⟨tr 1⟩ = 1` in `model₁`. -/
theorem auxP_zero_model₁ (x y : ℂ) : model₁.auxP 0 x y Fin.elim0 = 1 := by
  rw [auxP, connectedExpectation_one]
  simp [potentialQuotient_model₁, sourceQuotient_model₁, expectation_one_model₁]

/-- CHARACTERISATION. Where `D(x) ≠ 0`, `E(x, y) = ((V'(x) - y) S(y) - P_0(x, y)) D(x)`. -/
theorem spectralPolynomial_eq_of_denom_ne_zero {N : ℕ} (m : ExternalFieldModel N) {x : ℂ}
    (hx : m.denom.eval x ≠ 0) (y : ℂ) :
    m.spectralPolynomial x y = ((m.potentialDeriv x - y) * (minpoly ℂ m.source).eval y -
      m.auxP 0 x y Fin.elim0) * m.denom.eval x := by
  set Q := fun M : Matrix (Fin N) (Fin N) ℂ => -((aeval M m.denom)⁻¹ *
    divDiff (C (m.numer.eval x) * m.denom - C (m.denom.eval x) * m.numer) M x)
  have hq : ∀ M, (m.potentialQuotient x M * m.sourceQuotient y).trace =
      (m.denom.eval x)⁻¹ * (Q M * m.sourceQuotient y).trace := fun M => by
    rw [potentialQuotient, ← smul_neg, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  have hi : (∫ X, (m.potentialQuotient x (hermitianOfCoords X).1 * m.sourceQuotient y).trace *
      m.weight X) = (m.denom.eval x)⁻¹ *
        ∫ X, (Q (hermitianOfCoords X).1 * m.sourceQuotient y).trace * m.weight X := by
    simp_rw [hq, mul_assoc]
    exact integral_const_mul _ _
  rw [auxP, connectedExpectation_one, spectralPolynomial, expectation, expectation]
  simp only [Fin.cons_zero, hi, potentialDeriv, CharP.cast_eq_zero, zero_sub, zpow_neg_one]
  field_simp
  ring

/-- ORACLE. `E(x, y) = ((x - 1) - y)(y - 1) - 1` for `model₁` (`D P_0 = 1`, `S(y) = y - 1`). -/
theorem spectralPolynomial_model₁ (x y : ℂ) :
    model₁.spectralPolynomial x y = (x - 1 - y) * (y - 1) - 1 := by
  have hq : C (eval x (X - 1 : ℂ[X])) * (1 : ℂ[X]) - C (eval x (1 : ℂ[X])) * (X - 1) = C x - X := by
    simp only [eval_sub, eval_X, eval_one, map_sub, map_one, mul_one, one_mul]
    ring
  have hd : (C x - X : ℂ[X]).natDegree = 1 := by compute_degree!
  have hdiv : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, divDiff (C x - X) M x = -1 := fun M => by
    simp [divDiff, hd, Finset.sum_range_succ]
  have hQ : ∀ M : Matrix (Fin 1) (Fin 1) ℂ, (-((aeval M model₁.denom)⁻¹ *
      divDiff (C (model₁.numer.eval x) * model₁.denom - C (model₁.denom.eval x) * model₁.numer)
        M x) * model₁.sourceQuotient y).trace = 1 := fun M => by
    rw [sourceQuotient_model₁]
    dsimp only [model₁]
    rw [hq, hdiv]
    simp
  rw [spectralPolynomial]
  simp only [hQ, expectation_one_model₁]
  simp [model₁, minpoly.one]

/-- ORACLE. OUTSIDE THE SOURCE'S REGIME (size `0`). `E(x, y) = 1 - x y` for `modelD`
(`V' = 1/x`, `S = 1`, no eigenvalues). -/
theorem spectralPolynomial_modelD (x y : ℂ) : modelD.spectralPolynomial x y = 1 - x * y := by
  simp [spectralPolynomial, modelD, minpoly.subsingleton]
  ring

/-- DEGENERATE. At `x_1 = x_2` the added term is `1/0 = 0`, so `w_2(x, x) = w̄_2(x, x)` (the
page's letters: `w_2` renormalised, `w̄_2` bare). -/
theorem renormalizedCorrelator_two_self {N : ℕ} (m : ExternalFieldModel N) (x : ℂ) :
    m.renormalizedCorrelator 2 ![x, x] = m.correlator 2 ![x, x] := by
  simp [renormalizedCorrelator]

/-- DEGENERATE. OUTSIDE THE SOURCE'S REGIME (`N ≥ 1`). In the size-`0` model `w̄_2 = 0`, so
`w_2(x_1, x_2) = 1/(x_1 - x_2)²`. -/
theorem renormalizedCorrelator_two_of_size_zero (m : ExternalFieldModel 0) (x₁ x₂ : ℂ) :
    m.renormalizedCorrelator 2 ![x₁, x₂] = 1 / (x₁ - x₂) ^ 2 := by
  simp [renormalizedCorrelator, correlator_two, resolventTrace, expectation]

/-- CHARACTERISATION. `w_1 = w̄_1`, `u_1 = ū_1`: only `w̄_2` and `ū_0` are renormalized. -/
theorem renormalized_one {N : ℕ} (m : ExternalFieldModel N) (x y : ℂ) (xs : Fin 1 → ℂ) :
    m.renormalizedCorrelator 1 xs = m.correlator 1 xs ∧
      m.renormalizedAuxU 1 x y xs = m.auxU 1 x y xs := by
  simp [renormalizedCorrelator, renormalizedAuxU]

/-- ORACLE. `u_0 = ū_0 - S(y)` for `model₁`, i.e. `ū_0 - (y - 1)`. -/
theorem renormalizedAuxU_zero_model₁ (x y : ℂ) :
    model₁.renormalizedAuxU 0 x y Fin.elim0 = model₁.auxU 0 x y Fin.elim0 - (y - 1) := by
  simp [renormalizedAuxU, model₁, minpoly.one]

/-- CHARACTERISATION. `Y(x) = V'(x) - N⁻¹ ⟨tr 1/(x - M)⟩`. -/
theorem spectralY_eq {N : ℕ} (m : ExternalFieldModel N) (x : ℂ) :
    m.spectralY x = m.potentialDeriv x - (N : ℂ)⁻¹ * m.expectation (resolventTrace x) := by
  simp only [spectralY, renormalizedCorrelator, correlator_one]
  simp

/-- DEGENERATE. OUTSIDE THE SOURCE'S REGIME (`N ≥ 1`). For the size-`0` model `Y(x) = V'(x)` (no
eigenvalues). -/
theorem spectralY_of_size_zero (m : ExternalFieldModel 0) (x : ℂ) :
    m.spectralY x = m.potentialDeriv x := by
  simp [spectralY_eq]

/-- CHARACTERISATION. `N²` has the expansion `F^{(0)} = 1`, `F^{(g)} = 0` for `g ≥ 1`. -/
theorem hasGenusExpansion_sq :
    HasGenusExpansion (fun n => (n : ℂ) ^ 2) (fun g => if g = 0 then 1 else 0) := by
  intro G
  have h : ∀ n : ℕ, (n : ℂ) ^ 2 -
      ∑ g ∈ range (G + 1), (n : ℂ) ^ (2 - 2 * (g : ℤ)) * (if g = 0 then 1 else 0) = 0 := by
    intro n
    rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
    simp
  simp only [h]
  exact isLittleO_zero _ _

/-- NON-INSTANCE. `N²` does not have the zero expansion (the leading term is `o`, not `O`). -/
theorem not_hasGenusExpansion_sq_zero :
    ¬ HasGenusExpansion (fun n => (n : ℂ) ^ 2) (fun _ => 0) := by
  intro h
  have h0 := h 0
  simp only [mul_zero, Finset.sum_const_zero, sub_zero, CharP.cast_eq_zero, zpow_ofNat] at h0
  refine isLittleO_irrefl' ?_ h0
  refine (Filter.eventually_atTop.2 ⟨1, fun n hn => ?_⟩).frequently
  simp only [norm_pow, Complex.norm_natCast]
  positivity

/-- The external field `Λ̂ = diag(1, -1)` of Eq. (D-2) with `s = 2`, `n₁ = n₂ = 1`. -/
def diagSource : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, -1]

/-- `diag(1, -1)` is Hermitian: its entries are real. -/
theorem diagSource_isHermitian : diagSource.IsHermitian :=
  Matrix.isHermitian_diagonal_iff.2 fun i => by fin_cases i <;> simp [isSelfAdjoint_iff]

/-- The Gaussian model on `2 × 2` Hermitian matrices with external field `Λ̂ = diag(1, -1)`:
`V(t) = t²/2`, so `V'(x) = x` and `D = 1`; Eq. (D-1)–(D-2) with `n = 2`, `s = 2`, `λ̂₁ = 1`,
`λ̂₂ = -1`. The integral converges (`e^{-N Tr(M²/2)}` is a Gaussian on `H_2`), the source is
not scalar (`source_model₂_not_scalar`) and `S(y) = y² - 1` (`minpoly_source_model₂`).
Catalogue: qt-def-hermitian-matrix-model-with-external-source. -/
def model₂ : ExternalFieldModel 2 where
  source := diagSource
  source_isHermitian := diagSource_isHermitian
  numer := X
  denom := 1
  denom_ne_zero := one_ne_zero
  numer_denom_coprime := isCoprime_one_right
  potential t := ((t ^ 2 / 2 : ℝ) : ℂ)
  hasDerivAt_potential t _ := by
    have h : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t :=
      ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by
        rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat,
          mul_div_cancel_left₀ t two_ne_zero])
    simpa only [eval_X, eval_one, div_one] using h.ofReal_comp

/-- ORACLE. The external field of `model₂` is not zero: its `(1, 1)` entry is `1`. -/
theorem source_model₂_ne_zero : model₂.source ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp [model₂, diagSource] at h00

/-- ORACLE. `Tr Λ̂ = 1 + (-1) = 0` for `model₂`. -/
theorem trace_source_model₂ : model₂.source.trace = 0 := by
  simp [model₂, diagSource, Fin.sum_univ_two]

/-- ORACLE. The external field of `model₂` is not a scalar matrix: `Λ̂₁₁ = 1 ≠ -1 = Λ̂₂₂`. -/
theorem source_model₂_not_scalar (c : ℂ) : model₂.source ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have h00 : (1 : ℂ) = c := by simpa [model₂, diagSource] using congrFun (congrFun h 0) 0
  have h11 : (-1 : ℂ) = c := by simpa [model₂, diagSource] using congrFun (congrFun h 1) 1
  exact absurd (h00.trans h11.symm) (by norm_num)

/-- ORACLE. `Λ̂² = 1` for `model₂`. -/
theorem source_model₂_sq : model₂.source ^ 2 = 1 := by
  show diagSource ^ 2 = 1
  rw [diagSource, sq, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
    Matrix.diagonal_eq_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- ORACLE. `S = minpoly ℂ Λ̂` divides `y² - 1` for `model₂`. -/
theorem minpoly_source_model₂_dvd : minpoly ℂ model₂.source ∣ (X ^ 2 - 1 : ℂ[X]) :=
  minpoly.dvd ℂ _ (by simp [source_model₂_sq])

/-- ORACLE. `S(y) = ∏ᵢ (y - λ̂ᵢ) = (y - 1)(y + 1) = y² - 1` for `model₂`, Eq. (10-66): `y² - 1`
is monic, kills `Λ̂`, and no monic polynomial of degree `≤ 1` does, as `Λ̂` is not scalar. -/
theorem minpoly_source_model₂ : minpoly ℂ model₂.source = X ^ 2 - 1 := by
  have h2 : (X ^ 2 - 1 : ℂ[X]).degree = 2 := by compute_degree!
  refine (minpoly.unique ℂ _ (by monicity!) (by simp [source_model₂_sq]) ?_).symm
  intro q hq hq0
  by_contra hlt
  rw [not_le, h2] at hlt
  have hn : q.natDegree < 2 := (natDegree_lt_iff_degree_lt hq.ne_zero).2 (by exact_mod_cast hlt)
  have hqe := eq_X_add_C_of_degree_le_one (degree_le_of_natDegree_le (by omega : q.natDegree ≤ 1))
  rw [hqe] at hq0
  simp only [map_add, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at hq0
  have h00 : q.coeff 1 * 1 + q.coeff 0 = 0 := by
    simpa [model₂, diagSource] using congrFun (congrFun hq0 0) 0
  have h11 : q.coeff 1 * -1 + q.coeff 0 = 0 := by
    simpa [model₂, diagSource] using congrFun (congrFun hq0 1) 1
  have ha : q.coeff 1 = 0 := by linear_combination (h00 - h11) / 2
  have hb : q.coeff 0 = 0 := by linear_combination (h00 + h11) / 2
  rw [ha, hb] at hqe
  simp only [map_zero, zero_mul, add_zero] at hqe
  exact hq.ne_zero hqe

/-- The minimal polynomial of a diagonal matrix is the product of `X - μ` over its distinct
diagonal entries `μ`. -/
theorem minpoly_diagonal_eq_prod {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) :
    minpoly ℂ (Matrix.diagonal d) = ∏ μ ∈ univ.image d, (X - C μ) := by
  have hev : ∀ q : ℂ[X], aeval (Matrix.diagonal d) q = Matrix.diagonal fun i => q.eval (d i) := by
    intro q
    rw [show Matrix.diagonal d = Matrix.diagonalAlgHom ℂ d from rfl, aeval_algHom_apply]
    change Matrix.diagonal _ = _
    congr 1
    funext i
    rw [aeval_pi_apply₂, coe_aeval_eq_eval]
  have hint : IsIntegral ℂ (Matrix.diagonal d) := Algebra.IsIntegral.isIntegral _
  have hp : (∏ μ ∈ univ.image d, (X - C μ)).Monic :=
    monic_prod_of_monic _ _ fun μ _ => monic_X_sub_C μ
  refine eq_of_monic_of_associated (minpoly.monic hint) hp (associated_of_dvd_dvd ?_ ?_)
  · refine minpoly.dvd ℂ _ ?_
    rw [hev, ← Matrix.diagonal_zero]
    congr 1
    funext i
    rw [eval_prod]
    exact prod_eq_zero (mem_image_of_mem d (mem_univ i)) (by simp)
  · refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab => pairwise_coprime_X_sub_C (s := id) Function.injective_id hab) ?_
    intro μ hμ
    obtain ⟨i, -, rfl⟩ := mem_image.1 hμ
    rw [dvd_iff_isRoot, IsRoot.def]
    have h0 := congrFun (congrFun (minpoly.aeval ℂ (Matrix.diagonal d)) i) i
    rwa [hev, Matrix.diagonal_apply_eq, Matrix.zero_apply] at h0

/-- Agreement with Eq. (10-66): for every model, Mathlib's `minpoly ℂ Λ̂`, the `S` of the
module, is the source's `S(y) = ∏ᵢ (y - λ̂ᵢ)` over the distinct eigenvalues `λ̂₁, …, λ̂ₛ` of the
Hermitian external field `Λ̂` (spectral theorem, then `minpoly_diagonal_eq_prod`).
Catalogue: qt-def-minimal-polynomial-of-the-external-field-matrix. -/
theorem minpoly_source_eq_prod_eigenvalues {N : ℕ} (m : ExternalFieldModel N) :
    minpoly ℂ m.source =
      ∏ μ ∈ univ.image fun i => (m.source_isHermitian.eigenvalues i : ℂ), (X - C μ) := by
  conv_lhs => rw [m.source_isHermitian.spectral_theorem]
  rw [show minpoly ℂ (Unitary.conjStarAlgAut ℂ _ m.source_isHermitian.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ m.source_isHermitian.eigenvalues))) =
      minpoly ℂ (Matrix.diagonal (RCLike.ofReal ∘ m.source_isHermitian.eigenvalues)) from
    minpoly.algEquiv_eq
      (Unitary.conjStarAlgAut ℂ _ m.source_isHermitian.eigenvectorUnitary).toAlgEquiv _,
    minpoly_diagonal_eq_prod]
  rfl

open SpectralCurve.Sanity SpectralCurve.Sanity.GaussianWitness

/-- The Gaussian model of size `n` in an external field with two eigenvalues: `V(t) = t²/2`, and
`Λ̂` has the entry `1` at the even places of the diagonal and `-1` at the odd ones. -/
def twoValued (n : ℕ) : ExternalFieldModel n :=
  { gaussian n with
    source := Matrix.diagonal fun i => (-1) ^ (i : ℕ)
    source_isHermitian := Matrix.isHermitian_diagonal_iff.2 fun i => by
      simp [isSelfAdjoint_iff] }

/-- The coordinates of the external field of `twoValued`. -/
def twoValuedCoords (n : ℕ) (i j : Fin n) : ℝ := if i = j then (-1) ^ (i : ℕ) else 0

theorem gaussExponent_sub_twoValuedCoords {n : ℕ} (X : Fin n → Fin n → ℝ) :
    gaussExponent (X - twoValuedCoords n) =
      gaussExponent X - 2 * ∑ i, X i i * (-1) ^ (i : ℕ) + n := by
  have hi (i j : Fin n) : (if i = j then (X - twoValuedCoords n) i i ^ 2 else
        (X - twoValuedCoords n) i j ^ 2 + (X - twoValuedCoords n) j i ^ 2) =
      (if i = j then X i i ^ 2 else X i j ^ 2 + X j i ^ 2) +
        if i = j then 1 - 2 * (X i i * (-1) ^ (i : ℕ)) else 0 := by
    split_ifs with h
    · have h1 : ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
      simp only [Pi.sub_apply, twoValuedCoords, if_true]
      linear_combination h1
    · simp [twoValuedCoords, h, Ne.symm h]
  simp only [gaussExponent, hi, sum_add_distrib, sum_ite_eq, mem_univ, if_true, sum_sub_distrib,
    mul_sum]
  simp
  ring

/-- The weight of `twoValued` is that of the Gaussian model, moved by `Λ̂`, up to a constant. -/
theorem weight_twoValued {n : ℕ} (X : Fin n → Fin n → ℝ) :
    (twoValued n).weight X =
      Complex.exp (n ^ 2 / 2) * (gaussian n).weight (X - twoValuedCoords n) := by
  have h := sum_eigenvalues_sq (hermitianOfCoords X).2
  simp only [normSq_hermitianOfCoords] at h
  have hs : ((hermitianOfCoords X).1 * (twoValued n).source).trace =
      ((∑ i, X i i * (-1) ^ (i : ℕ) : ℝ) : ℂ) := by
    simp [twoValued, Matrix.trace, hermitianOfCoords]
  rw [weight_gaussian, gaussExponent_sub_twoValuedCoords, weight, hs]
  simp only [twoValued, gaussian, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [gaussExponent, ← h]
  push_cast
  rw [← Finset.sum_div]
  ring

theorem partitionFunction_twoValued_ne_zero {n : ℕ} (hn : 0 < n) :
    (twoValued n).partitionFunction ≠ 0 := by
  have h := partitionFunction_gaussian_ne_zero hn
  rw [partitionFunction] at h ⊢
  simp_rw [weight_twoValued, integral_const_mul]
  rw [integral_sub_right_eq_self (fun X => (gaussian n).weight X) (twoValuedCoords n)]
  exact mul_ne_zero (Complex.exp_ne_zero _) h

/-- `S(y) = y² - 1` for `twoValued`, of every size `n ≥ 2`. -/
theorem minpoly_source_twoValued {n : ℕ} (hn : 2 ≤ n) :
    minpoly ℂ (twoValued n).source = X ^ 2 - 1 := by
  have h : (univ.image fun i : Fin n => (-1 : ℂ) ^ (i : ℕ)) = {1, -1} := by
    ext z
    simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      exact neg_one_pow_eq_or ℂ _
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega⟩, by simp⟩
      · exact ⟨⟨1, by omega⟩, by simp⟩
  rw [twoValued, minpoly_diagonal_eq_prod, h, prod_pair (by norm_num)]
  simp only [map_one, map_neg]
  ring

/-- For `n ≥ 2` the polynomial of `twoValued` is `(x - y)(y² - 1) - y - (Tr Λ̂)/n`, and `Tr Λ̂` is
`0` or `1`. -/
theorem spectralPolynomial_twoValued {n : ℕ} (hn : 2 ≤ n) (x y : ℂ) :
    (twoValued n).spectralPolynomial x y =
      (x - y) * (y ^ 2 - 1) - y - (n : ℂ)⁻¹ * if Even n then 0 else 1 := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hS := minpoly_source_twoValued hn
  have hd : (X ^ 2 - 1 : ℂ[X]).natDegree = 2 := by compute_degree!
  have hd' : (C x - X : ℂ[X]).natDegree = 1 := by compute_degree!
  have hq : (twoValued n).sourceQuotient y = y • 1 + (twoValued n).source := by
    rw [sourceQuotient, hS, divDiff, hd]
    simp [sum_range_succ, coeff_one, coeff_X_pow]
    abel
  have ht : (twoValued n).source.trace = if Even n then 0 else 1 := by
    rw [twoValued, Matrix.trace_diagonal, Fin.sum_univ_eq_sum_range (fun i => (-1 : ℂ) ^ i) n,
      neg_one_geom_sum]
  rw [spectralPolynomial, hS, expectation_eq_of_forall (c := n * y + if Even n then 0 else 1)
    (partitionFunction_twoValued_ne_zero (by omega))]
  · simp only [twoValued, gaussian, eval_X, eval_one, eval_sub, eval_pow]
    field_simp
    ring
  · intro M
    rw [hq, ← ht]
    have hM : -((aeval M (twoValued n).denom)⁻¹ * divDiff (C ((twoValued n).numer.eval x) *
        (twoValued n).denom - C ((twoValued n).denom.eval x) * (twoValued n).numer) M x) = 1 := by
      simp [twoValued, gaussian, divDiff, hd', sum_range_succ]
    rw [hM, one_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one]
    simp [mul_comm]

/-- Where `E_M^ext(x, y)` has a limit as `N → ∞`, the point lies on the classical spectral curve if
and only if the limit is `0`. -/
theorem mem_classicalSpectralCurve_iff {ms : ∀ n, ExternalFieldModel n} {x y L : ℂ}
    (h : Tendsto (fun n => (ms n).spectralPolynomial x y) atTop (nhds L)) :
    (x, y) ∈ classicalSpectralCurve ms ↔ L = 0 :=
  ⟨fun h' => tendsto_nhds_unique h h', fun hL => by rwa [hL] at h⟩

/-- CHARACTERISATION. If `E^{(0)}` is the leading polynomial of the family, the classical spectral
curve is `E^{(0)}(x, y) = 0`. -/
theorem classicalSpectralCurve_eq_of_isLeading {ms : ∀ n, ExternalFieldModel n}
    {E₀ : MvPolynomial (Fin 2) ℂ} (h : IsLeadingSpectralPolynomial ms E₀) :
    classicalSpectralCurve ms = {p | MvPolynomial.eval ![p.1, p.2] E₀ = 0} :=
  Set.ext fun p => mem_classicalSpectralCurve_iff (h p.1 p.2)

open scoped ContDiff Manifold in
/-- CHARACTERISATION. The finite points of the spectral curve `Σ` of the family are mapped by
`(x, y)` onto the classical spectral curve. -/
theorem image_finite_eq_classicalSpectralCurve {ms : ∀ n, ExternalFieldModel n} {Y : Type*}
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ω Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] (S : SpectralCurve ms Y) :
    {q : ℂ × ℂ | ∃ p, AnalyticAt ℂ (S.x ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
      AnalyticAt ℂ (S.y ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) ∧
        (S.x p, S.y p) = q} = classicalSpectralCurve ms :=
  (image_finite_eq S).trans (classicalSpectralCurve_eq_of_isLeading S.isLeading).symm

/-- CHARACTERISATION. The curve does not depend on any finite number of the sizes. -/
theorem classicalSpectralCurve_congr {ms ms' : ∀ n, ExternalFieldModel n}
    (h : ∀ᶠ n in atTop, ms n = ms' n) : classicalSpectralCurve ms = classicalSpectralCurve ms' :=
  Set.ext fun _ => tendsto_congr' (h.mono fun _ hn => by simp only [hn])

/-- ORACLE. Without an external field the Gaussian model has the curve `y (x - y) = 1`. -/
theorem classicalSpectralCurve_gaussian :
    classicalSpectralCurve gaussian = {p | p.2 * (p.1 - p.2) = 1} := by
  rw [classicalSpectralCurve_eq_of_isLeading isLeadingSpectralPolynomial_gaussian]
  ext p
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, eval_gaussianLeading, sub_eq_zero, mul_comm]

/-- ORACLE. For the potentials `V_N(t) = (1 + 1/(N + 1)) t`, which tend to `V(t) = t`, the curve is
`(1 - y) y = 0`. At no size does the point `(0, 1)` satisfy the equation of that size. -/
theorem classicalSpectralCurve_linearModel :
    classicalSpectralCurve (fun n => linearModel (1 + 1 / (n + 1)) n) =
      {p | (1 - p.2) * p.2 = 0} := by
  refine Set.ext fun p => mem_classicalSpectralCurve_iff ?_
  have h : Tendsto (fun n : ℕ => (1 + 1 / ((n : ℂ) + 1) - p.2) * p.2) atTop
      (nhds ((1 + 0 - p.2) * p.2)) :=
    ((tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat).sub_const _).mul_const _
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [spectralPolynomial_linearModel _ hn]

/-- Example. The classical spectral curve of the Gaussian model in an external field with the two
eigenvalues `1` and `-1`, each on half of the space, is `(x - y)(y² - 1) = y`. -/
theorem classicalSpectralCurve_twoValued :
    classicalSpectralCurve twoValued = {p | (p.1 - p.2) * (p.2 ^ 2 - 1) = p.2} := by
  have h0 : Tendsto (fun n : ℕ => (n : ℂ)⁻¹ * if Even n then 0 else 1) atTop (nhds 0) := by
    refine squeeze_zero_norm (fun n => ?_) tendsto_inv_atTop_nhds_zero_nat
    split_ifs <;> simp
  ext p
  have h : Tendsto (fun n => (twoValued n).spectralPolynomial p.1 p.2) atTop
      (nhds ((p.1 - p.2) * (p.2 ^ 2 - 1) - p.2 - 0)) := by
    refine (tendsto_const_nhds.sub h0).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [spectralPolynomial_twoValued hn]
  rw [Set.mem_ofPred_eq, ← sub_eq_zero, ← sub_zero (_ - p.2)]
  exact mem_classicalSpectralCurve_iff h

/-- The curve belongs to the limit of large matrices: `(0, 0)` is on the curve of `twoValued`, and
at no odd size `n ≥ 2` does the polynomial of that size vanish there. -/
theorem spectralPolynomial_twoValued_ne_zero {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) :
    ((0 : ℂ), (0 : ℂ)) ∈ classicalSpectralCurve twoValued ∧
      (twoValued n).spectralPolynomial 0 0 ≠ 0 := by
  refine ⟨by simp [classicalSpectralCurve_twoValued], ?_⟩
  rw [spectralPolynomial_twoValued hn, if_neg (Nat.not_even_iff_odd.2 hodd)]
  simp
  omega

end RandomMatrix.ExternalFieldModel.Sanity

end

namespace ExternalFieldSanity

/-- A set partition has no empty block. -/
lemma empty_notMem_of_mem_setPartitions {k : ℕ} {ps : Finset (Finset (Fin k))}
    (h : ps ∈ RandomMatrix.setPartitions k) : ∅ ∉ ps := by
  simp only [RandomMatrix.setPartitions, Finset.mem_filter, Finset.mem_powerset] at h
  exact h.2.1

/-- Every `i : Fin k` lies in exactly one block of a set partition of `Fin k`. -/
lemma existsUnique_mem_of_mem_setPartitions {k : ℕ} {ps : Finset (Finset (Fin k))}
    (h : ps ∈ RandomMatrix.setPartitions k) (i : Fin k) : ∃! B, B ∈ ps ∧ i ∈ B := by
  simp only [RandomMatrix.setPartitions, Finset.mem_filter, Finset.mem_powerset] at h
  obtain ⟨-, -, hsup, hdisj⟩ := h
  have hi : i ∈ ps.sup id := hsup ▸ Finset.mem_univ i
  obtain ⟨B, hB, hiB⟩ := Finset.mem_sup.1 hi
  refine ⟨B, ⟨hB, hiB⟩, fun C hC => ?_⟩
  by_contra hne
  exact Finset.disjoint_left.1 (hdisj C hC.1 B hB hne) hC.2 hiB

/-- A product over `Fin k` regroups along the blocks of any set partition,
`∏_{B ∈ π} ∏_{i ∈ B} g_i = ∏_i g_i`, because every index lies in exactly one block (this is how the
cumulant formula groups the factors `f_i`); tests `setPartitions`. -/
theorem prod_prod_of_mem_setPartitions {k : ℕ} {ps : Finset (Finset (Fin k))}
    (h : ps ∈ RandomMatrix.setPartitions k) (g : Fin k → ℂ) :
    ∏ B ∈ ps, ∏ i ∈ B, g i = ∏ i, g i := by
  simp only [RandomMatrix.setPartitions, Finset.mem_filter, Finset.mem_powerset] at h
  obtain ⟨-, -, hsup, hdisj⟩ := h
  have hu : ps.biUnion id = Finset.univ := by
    rw [← Finset.sup_eq_biUnion, hsup]
  have hp := Finset.prod_biUnion (s := ps) (t := id) (f := g) hdisj
  rw [hu] at hp
  exact hp.symm

/-- `{{0, 2}, {1}}` is a set partition of `Fin 3`. -/
theorem pair_singleton_mem_setPartitions_three :
    ({{0, 2}, {1}} : Finset (Finset (Fin 3))) ∈ RandomMatrix.setPartitions 3 := by
  simp only [RandomMatrix.setPartitions, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun B _ => Finset.mem_powerset.2 (Finset.subset_univ B), by decide, by decide, by decide⟩

/-- The closed member of `prod_prod_of_mem_setPartitions` at the set partition `{{0, 2}, {1}}` of
`Fin 3`: the product over its blocks is `g 0 * g 1 * g 2`. -/
theorem prod_prod_pair_singleton (g : Fin 3 → ℂ) :
    ∏ B ∈ ({{0, 2}, {1}} : Finset (Finset (Fin 3))), ∏ i ∈ B, g i = g 0 * g 1 * g 2 := by
  rw [prod_prod_of_mem_setPartitions pair_singleton_mem_setPartitions_three g, Fin.prod_univ_three]

/-- OBJECT OF THIS TEST FILE ONLY. The kernel of a map `f : Fin k → Fin x`: the set of its nonempty
fibres. -/
def fibres {k x : ℕ} (f : Fin k → Fin x) : Finset (Finset (Fin k)) :=
  Finset.univ.image fun i => Finset.univ.filter fun j => f j = f i

/-- The fibres of a map form a set partition of its domain. -/
lemma fibres_mem_setPartitions {k x : ℕ} (f : Fin k → Fin x) :
    fibres f ∈ RandomMatrix.setPartitions k := by
  have hself : ∀ i, i ∈ Finset.univ.filter fun j => f j = f i := fun i =>
    Finset.mem_filter.2 ⟨Finset.mem_univ i, rfl⟩
  simp only [RandomMatrix.setPartitions, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨fun B _ => Finset.mem_powerset.2 (Finset.subset_univ B), ?_, ?_, ?_⟩
  · intro h
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
    have hmem := hself i
    rw [hi] at hmem
    exact Finset.notMem_empty i hmem
  · refine Finset.eq_univ_iff_forall.2 fun i => ?_
    exact Finset.mem_sup.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), hself i⟩
  · intro a ha b hb hab
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hb
    refine Finset.disjoint_left.2 fun j hja hjb => hab ?_
    have h3 : f i = f i' := ((Finset.mem_filter.1 hja).2).symm.trans (Finset.mem_filter.1 hjb).2
    ext l
    rw [Finset.mem_filter, Finset.mem_filter, h3]

/-- The maps `Fin k → Fin x` with a given kernel `ps` are as many as the injections of the set of
blocks of `ps` into `Fin x`. -/
lemma card_filter_fibres_eq {k x : ℕ} {ps : Finset (Finset (Fin k))}
    (hps : ps ∈ RandomMatrix.setPartitions k) :
    (Finset.univ.filter fun f : Fin k → Fin x => fibres f = ps).card =
      x.descFactorial ps.card := by
  have h0 : ∅ ∉ ps := empty_notMem_of_mem_setPartitions hps
  have hex : ∀ i : Fin k, ∃! B, B ∈ ps ∧ i ∈ B := existsUnique_mem_of_mem_setPartitions hps
  have hne : ∀ B : {B // B ∈ ps}, ∃ i, i ∈ B.1 := fun B =>
    Finset.nonempty_iff_ne_empty.2 fun h => h0 (h ▸ B.2)
  choose rep hrep using hne
  have hblk : ∀ i : Fin k, ∃ B : {B // B ∈ ps}, i ∈ B.1 := fun i => by
    obtain ⟨B, hB, -⟩ := hex i
    exact ⟨⟨B, hB.1⟩, hB.2⟩
  choose blk hblk using hblk
  have huniq : ∀ (i : Fin k) (B : {B // B ∈ ps}), i ∈ B.1 → blk i = B := fun i B hi =>
    Subtype.ext ((hex i).unique ⟨(blk i).2, hblk i⟩ ⟨B.2, hi⟩)
  have hcard : (Finset.univ.filter fun g : {B // B ∈ ps} → Fin x => Function.Injective g).card =
      x.descFactorial ps.card := by
    rw [← Fintype.card_subtype, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _),
      Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe]
  have hfib : ∀ f : Fin k → Fin x, fibres f = ps → ∀ B : {B // B ∈ ps},
      B.1 = Finset.univ.filter fun j => f j = f (rep B) := by
    intro f hf B
    have hmem : (Finset.univ.filter fun j => f j = f (rep B)) ∈ ps :=
      hf ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (rep B))
    exact (hex (rep B)).unique ⟨B.2, hrep B⟩
      ⟨hmem, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩
  rw [← hcard]
  refine Finset.card_nbij' (fun f B => f (rep B)) (fun g i => g (blk i)) ?_ ?_ ?_ ?_
  · intro f hf
    have hf' : fibres f = ps := (Finset.mem_filter.1 hf).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun B B' hBB' => Subtype.ext ?_⟩
    have hBB'' : f (rep B) = f (rep B') := hBB'
    rw [hfib f hf' B, hfib f hf' B', hBB'']
  · intro g hg
    have hinj : Function.Injective g := (Finset.mem_filter.1 hg).2
    have hfibre : ∀ i, (Finset.univ.filter fun j => g (blk j) = g (blk i)) = (blk i).1 := by
      intro i
      ext j
      rw [Finset.mem_filter]
      constructor
      · intro h
        rw [← hinj h.2]
        exact hblk j
      · intro h
        exact ⟨Finset.mem_univ j, by rw [huniq j (blk i) h]⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    ext B
    constructor
    · intro hB
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hB
      rw [hfibre i]
      exact (blk i).2
    · intro hB
      refine Finset.mem_image.2 ⟨rep ⟨B, hB⟩, Finset.mem_univ _, ?_⟩
      rw [hfibre, huniq (rep ⟨B, hB⟩) ⟨B, hB⟩ (hrep _)]
  · intro f hf
    have hf' : fibres f = ps := (Finset.mem_filter.1 hf).2
    funext i
    have hi := hblk i
    rw [hfib f hf' (blk i)] at hi
    exact (Finset.mem_filter.1 hi).2.symm
  · intro g _
    funext B
    show g (blk (rep B)) = g B
    rw [huniq (rep B) B (hrep B)]

/-- `Σ_{π ∈ setPartitions k} x (x - 1) ⋯ (x - |π| + 1) = x ^ k`, the count of the maps
`Fin k → Fin x` by their kernel, which is the identity `x ^ k = Σ_j S(k, j) (x)_j` for the Stirling
numbers of the second kind `S(k, j)`, the numbers of set partitions of `Fin k` into `j` blocks;
tests `setPartitions`. -/
theorem sum_descFactorial_card_setPartitions (k x : ℕ) :
    ∑ ps ∈ RandomMatrix.setPartitions k, x.descFactorial ps.card = x ^ k := by
  have h1 : (Finset.univ : Finset (Fin k → Fin x)).card =
      ∑ ps ∈ RandomMatrix.setPartitions k,
        (Finset.univ.filter fun f : Fin k → Fin x => fibres f = ps).card :=
    Finset.card_eq_sum_card_fiberwise fun f _ => fibres_mem_setPartitions f
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at h1
  rw [h1]
  exact Finset.sum_congr rfl fun ps hps => (card_filter_fibres_eq hps).symm

/-- The closed member `k = 3`, `x = 3` of `sum_descFactorial_card_setPartitions`: over the set
partitions of `Fin 3` the falling factorials of `3` at the numbers of blocks add up to `27`
(`3 + 3 · 6 + 6`). -/
theorem sum_descFactorial_card_setPartitions_three :
    ∑ ps ∈ RandomMatrix.setPartitions 3, (3 : ℕ).descFactorial ps.card = 3 ^ 3 :=
  sum_descFactorial_card_setPartitions 3 3

/-- `Fin 3` has five set partitions (one with one block, three with two, one with three). -/
theorem card_setPartitions_three : (RandomMatrix.setPartitions 3).card = 5 := by decide

/-- For a Hermitian matrix `M` with eigenvalues `λ_i` and `x` off its spectrum,
`tr 1/(x - M) = Σ_i 1/(x - λ_i)`; tests `resolventTrace`. -/
theorem resolventTrace_eq_sum_eigenvalues {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) {x : ℂ} (hx : ∀ i, x ≠ (hM.eigenvalues i : ℂ)) :
    RandomMatrix.resolventTrace x M = ∑ i, (x - (hM.eigenvalues i : ℂ))⁻¹ := by
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Fin N) (Fin N) ℂ, U = hM.eigenvectorUnitary := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin N → ℂ, d = fun i => (hM.eigenvalues i : ℂ) := ⟨_, rfl⟩
  have hspec : U * Matrix.diagonal d * star U = M := by
    rw [hU, hd]
    exact hM.spectral_theorem.symm
  have hUU : star U * U = 1 := by
    rw [hU]
    exact Unitary.coe_star_mul_self hM.eigenvectorUnitary
  have hUU' : U * star U = 1 := by
    rw [hU]
    exact Unitary.coe_mul_star_self hM.eigenvectorUnitary
  have hdiag : Matrix.diagonal (fun i => x - d i) =
      x • (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal d := by
    ext i j
    by_cases h : i = j
    · subst h
      rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h, smul_eq_mul, mul_zero, sub_zero]
  have h1 : U * Matrix.diagonal (fun i => x - d i) * star U =
      x • (1 : Matrix (Fin N) (Fin N) ℂ) - M := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, hspec, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hUU']
  have hres : (x • (1 : Matrix (Fin N) (Fin N) ℂ) - M) *
      (U * Matrix.diagonal (fun i => (x - d i)⁻¹) * star U) = 1 := by
    have hone : (fun i => (x - d i) * (x - d i)⁻¹) = fun _ => (1 : ℂ) :=
      funext fun i => mul_inv_cancel₀ (sub_ne_zero.2 (by rw [hd]; exact hx i))
    calc (x • (1 : Matrix (Fin N) (Fin N) ℂ) - M) *
          (U * Matrix.diagonal (fun i => (x - d i)⁻¹) * star U)
        = U * (Matrix.diagonal (fun i => x - d i) * (star U * U) *
            Matrix.diagonal (fun i => (x - d i)⁻¹)) * star U := by
          rw [← h1]
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hUU, Matrix.mul_one, Matrix.diagonal_mul_diagonal, hone, Matrix.diagonal_one,
            Matrix.mul_one, hUU']
  rw [RandomMatrix.resolventTrace, Matrix.inv_eq_right_inv hres, Matrix.trace_mul_cycle, hUU,
    Matrix.one_mul, Matrix.trace_diagonal, hd]

/-- A closed member at a matrix that is not diagonal: the resolvent trace of the swap matrix at
`x = 2` is `1/(2 - 1) + 1/(2 + 1) = 4/3`. -/
theorem resolventTrace_two_swap : RandomMatrix.resolventTrace (2 : ℂ) !![0, 1; 1, 0] = 4 / 3 := by
  have e : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - !![0, 1; 1, 0] = !![2, -1; -1, 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have h : (!![2, -1; -1, 2] : Matrix (Fin 2) (Fin 2) ℂ) * !![2 / 3, 1 / 3; 1 / 3, 2 / 3] = 1 := by
    rw [Matrix.mul_fin_two, Matrix.one_fin_two]
    norm_num
  rw [RandomMatrix.resolventTrace, e, Matrix.inv_eq_right_inv h, Matrix.trace_fin_two_of]
  norm_num

/-- A closed member at the external field `diagSource = diag(1, -1)` of this file: its resolvent
trace at `x = 2` is `4/3`. The point `x = 2` is a choice of this file. -/
theorem resolventTrace_two_diagSource : RandomMatrix.resolventTrace (2 : ℂ)
    RandomMatrix.ExternalFieldModel.Sanity.diagSource = 4 / 3 := by
  have e : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
      RandomMatrix.ExternalFieldModel.Sanity.diagSource = !![1, 0; 0, 3] := by
    rw [Matrix.one_fin_two, RandomMatrix.ExternalFieldModel.Sanity.diagSource]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal_apply]
  rw [RandomMatrix.resolventTrace, e, Matrix.inv_def, Matrix.det_fin_two_of,
    Matrix.adjugate_fin_two_of, Matrix.trace_smul, Matrix.trace_fin_two_of]
  norm_num [Ring.inverse_eq_inv']

/-- The coordinates `X = ((1, 2), (3, 4))` give the Hermitian matrix with diagonal `1, 4` and
entry `2 + 3i` above the diagonal: a closed value of `hermitianOfCoords` at `N = 2`. -/
theorem hermitianOfCoords_two : (RandomMatrix.hermitianOfCoords ![![1, 2], ![3, 4]]).1 =
    !![1, ⟨2, 3⟩; ⟨2, -3⟩, 4] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end ExternalFieldSanity
