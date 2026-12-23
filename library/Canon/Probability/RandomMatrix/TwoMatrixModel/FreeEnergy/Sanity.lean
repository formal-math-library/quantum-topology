import Canon.Probability.RandomMatrix.TwoMatrixModel.FreeEnergy
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open Complex Filter Topology Manifold
open scoped ContDiff Real Kronecker

noncomputable section

namespace RandomMatrix.TwoMatrixModel.FreeEnergySanity

theorem limUnder_of_eventually_eq {u : ℕ → ℂ} {c : ℂ} (h : ∀ᶠ N in atTop, u N = c) :
    limUnder atTop u = c :=
  (tendsto_const_nhds.congr' (h.mono fun _ hN => hN.symm)).limUnder_eq

/-- Characterisation: `a N² + b` has leading coefficient `a`. -/
theorem genusExpansionCoeff_quadratic_zero (a b : ℂ) :
    genusExpansionCoeff (fun N => (N : ℂ)) (fun N => a * N ^ 2 + b) 0 = a := by
  rw [genusExpansionCoeff]
  apply Filter.Tendsto.limUnder_eq
  have h := (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow 2).const_mul b).const_add a
  rw [zero_pow two_ne_zero, mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [Fin.sum_univ_zero, sub_zero, Nat.cast_zero, mul_zero, zero_sub, zpow_neg, zpow_two]
  field_simp

/-- Characterisation: `a N² + b` has genus-one coefficient `b` (the subleading term is kept). -/
theorem genusExpansionCoeff_quadratic_one (a b : ℂ) :
    genusExpansionCoeff (fun N => (N : ℂ)) (fun N => a * N ^ 2 + b) 1 = b := by
  have h0 := genusExpansionCoeff_quadratic_zero a b
  rw [genusExpansionCoeff]
  apply limUnder_of_eventually_eq
  refine Eventually.of_forall fun N => ?_
  simp only [Fin.sum_univ_one, Fin.val_zero, h0]
  simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero, sub_self, zpow_zero,
    zpow_two, one_mul]
  ring

theorem ratTaylorCoeff_one (p : Polynomial ℂ) (x₀ : ℂ) (j : ℕ) :
    ratTaylorCoeff p 1 x₀ j = (Polynomial.taylor x₀ p).coeff j := by
  simp [ratTaylorCoeff, Polynomial.taylor_one, Polynomial.coeff_coe]

/-- `V₁'(x) = x² - x`, `V₂'(y) = y`, saddle points `(0, 0)`, `(2, 2)`, fillings `(1, 2)`. -/
abbrev twoSaddle : TwoMatrixModel where
  numer₁ := Polynomial.X ^ 2 - Polynomial.X
  denom₁ := 1
  numer₂ := Polynomial.X
  denom₂ := 1
  coprime₁ := isCoprime_one_right
  coprime₂ := isCoprime_one_right
  d := 2
  saddleX := ![0, 2]
  saddleY := ![0, 2]
  saddle_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  denom₁_ne := fun _ => by simp
  denom₂_ne := fun _ => by simp
  saddle₁ := fun i => by fin_cases i <;> norm_num
  saddle₂ := fun i => by simp
  nondegenerate := fun i => by
    rw [ratTaylorCoeff_one, ratTaylorCoeff_one, Polynomial.taylor_coeff_one,
      Polynomial.taylor_coeff_one]
    fin_cases i <;> norm_num
  filling := ![1, 2]

theorem constantCoeff_kronecker_det (m : TwoMatrixModel) (s : Bool) (i j : Fin m.d) (c c' : ℂ) :
    MvPolynomial.constantCoeff ((c • 1 + m.entryMatrix s i) ⊗ₖ 1 -
      1 ⊗ₖ (c' • 1 + m.entryMatrix s j)).det = (c - c') ^ (m.filling i * m.filling j) := by
  rw [RingHom.map_det]
  have hM : (MvPolynomial.constantCoeff : MvPolynomial m.Var ℂ →+* ℂ).mapMatrix
      ((c • 1 + m.entryMatrix s i) ⊗ₖ 1 - 1 ⊗ₖ (c' • 1 + m.entryMatrix s j)) =
      (c - c') • (1 : Matrix (Fin (m.filling i) × Fin (m.filling j)) _ ℂ) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    by_cases h1 : a = a' <;> by_cases h2 : b = b' <;>
      simp [h1, h2, TwoMatrixModel.entryMatrix, MvPolynomial.constantCoeff_smul]
  rw [hM, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

/-- The `T⁰` term of `Z_2MM`: `Π_{j<i} ((X_i - X_j)(Y_i - Y_j))^{n_i n_j}`. -/
theorem constantCoeff_vandermonde (m : TwoMatrixModel) :
    MvPolynomial.constantCoeff m.vandermonde = ∏ i, ∏ j, if j < i then
      (m.saddleX i - m.saddleX j) ^ (m.filling i * m.filling j) *
        (m.saddleY i - m.saddleY j) ^ (m.filling i * m.filling j) else 1 := by
  simp only [TwoMatrixModel.vandermonde, map_prod]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  split_ifs
  · rw [map_mul, constantCoeff_kronecker_det, constantCoeff_kronecker_det]
  · exact map_one _

theorem freeEnergy_coeff_zero (m : TwoMatrixModel) :
    PowerSeries.coeff 0 m.freeEnergy = -log (MvPolynomial.constantCoeff m.vandermonde) := by
  rw [TwoMatrixModel.freeEnergy, formalNegLog, PowerSeries.coeff_mk, if_pos rfl,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, TwoMatrixModel.partitionFunction,
    TwoMatrixModel.formalIntegral, PowerSeries.coeff_mk]
  simp [TwoMatrixModel.integralCoeff, wickMoment]

theorem size_scale (N : ℕ) : ((twoSaddle.scaleFilling N).size : ℂ) = 3 * N := by
  have h : (twoSaddle.scaleFilling N).size = N * 1 + N * 2 := by
    show ∑ i : Fin 2, N * (![1, 2] : Fin 2 → ℕ) i = N * 1 + N * 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h]
  push_cast
  ring

theorem vandermonde_scale (N : ℕ) :
    MvPolynomial.constantCoeff (twoSaddle.scaleFilling N).vandermonde = (2 : ℂ) ^ (4 * N ^ 2) := by
  rw [constantCoeff_vandermonde]
  show (∏ i : Fin 2, ∏ j : Fin 2, if j < i then
      ((![0, 2] : Fin 2 → ℂ) i - ![0, 2] j) ^ (N * (![1, 2] : Fin 2 → ℕ) i * (N * ![1, 2] j)) *
        ((![0, 2] : Fin 2 → ℂ) i - ![0, 2] j) ^ (N * (![1, 2] : Fin 2 → ℕ) i * (N * ![1, 2] j))
      else 1) = (2 : ℂ) ^ (4 * N ^ 2)
  rw [Fin.prod_univ_two, Fin.prod_univ_two, Fin.prod_univ_two, if_neg (lt_irrefl (0 : Fin 2)),
    if_neg (show ¬ (1 : Fin 2) < 0 by decide), if_pos (show (0 : Fin 2) < 1 by decide),
    if_neg (lt_irrefl (1 : Fin 2))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, sub_zero, ← pow_add]
  congr 1
  ring

theorem log_two_pow (k : ℕ) : log ((2 : ℂ) ^ k) = k * (Real.log 2 : ℂ) := by
  have h := Complex.natCast_log (n := 2 ^ k)
  push_cast at h
  rw [← h, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]

/-- `B₀(N, 2N) = -2N² ln 4`: the Vandermonde term at fillings `(N, 2N)`. -/
theorem freeEnergy_scale_coeff_zero (N : ℕ) :
    PowerSeries.coeff 0 (twoSaddle.scaleFilling N).freeEnergy =
      -(4 * (N : ℂ) ^ 2 * Real.log 2) := by
  rw [freeEnergy_coeff_zero, vandermonde_scale, log_two_pow, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]

/-- The genus expansion at `k = 0` is that of the per-factor-log branch of `-ln Z₀`. -/
theorem freeEnergyGenusCoeff_zero (m : TwoMatrixModel) (g : ℕ) :
    m.freeEnergyGenusCoeff 0 g = genusExpansionCoeff (fun N => ((m.scaleFilling N).size : ℂ))
      (fun N => -∑ i, ∑ j, if j < i then
        (((m.scaleFilling N).filling i * (m.scaleFilling N).filling j : ℕ) : ℂ) *
          (log (m.saddleX i - m.saddleX j) + log (m.saddleY i - m.saddleY j)) else 0) g := by
  simp only [TwoMatrixModel.freeEnergyGenusCoeff, if_true]

/-- The branch of `B₀` at fillings `(N, 2N)`: `-2N² (ln 2 + ln 2) = -2N² ln 4`. -/
theorem logVandermonde_scale (N : ℕ) :
    (-∑ i, ∑ j, if j < i then
        (((twoSaddle.scaleFilling N).filling i * (twoSaddle.scaleFilling N).filling j : ℕ) : ℂ) *
          (log (twoSaddle.saddleX i - twoSaddle.saddleX j) +
            log (twoSaddle.saddleY i - twoSaddle.saddleY j)) else 0) =
      -(4 * (N : ℂ) ^ 2 * Real.log 2) := by
  have h2 : log (2 : ℂ) = (Real.log 2 : ℂ) := by
    have h := Complex.natCast_log (n := 2)
    push_cast at h
    exact h.symm
  show (-∑ i : Fin 2, ∑ j : Fin 2, if j < i then
      (((N * (![1, 2] : Fin 2 → ℕ) i * (N * ![1, 2] j) : ℕ)) : ℂ) *
        (log ((![0, 2] : Fin 2 → ℂ) i - ![0, 2] j) + log ((![0, 2] : Fin 2 → ℂ) i - ![0, 2] j))
      else 0) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, if_neg (lt_irrefl (0 : Fin 2)),
    if_neg (show ¬ (1 : Fin 2) < 0 by decide), if_pos (show (0 : Fin 2) < 1 by decide),
    if_neg (lt_irrefl (1 : Fin 2))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, h2]
  push_cast
  ring

/-- The `T⁰` term of `F_2MM^{(0)}` for `twoSaddle` is `-(n₀n₁/n²) ln((X₁-X₀)(Y₁-Y₀))`
`= -(2/9) ln 4`. -/
theorem genusFreeEnergy_twoSaddle_zero :
    PowerSeries.coeff 0 (twoSaddle.genusFreeEnergy 0) = -(4 / 9 * Real.log 2) := by
  rw [TwoMatrixModel.genusFreeEnergy, PowerSeries.coeff_mk, freeEnergyGenusCoeff_zero,
    genusExpansionCoeff]
  apply limUnder_of_eventually_eq
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [size_scale, logVandermonde_scale, Fin.sum_univ_zero, sub_zero, Nat.cast_zero,
    mul_zero, zero_sub, zpow_neg, zpow_two]
  field_simp
  ring

/-- The Vandermonde term has no genus-one part: the `T⁰` term of `F_2MM^{(1)}` is `0`. -/
theorem genusFreeEnergy_twoSaddle_one : PowerSeries.coeff 0 (twoSaddle.genusFreeEnergy 1) = 0 := by
  have h0 := genusFreeEnergy_twoSaddle_zero
  rw [TwoMatrixModel.genusFreeEnergy, PowerSeries.coeff_mk, freeEnergyGenusCoeff_zero] at h0
  rw [TwoMatrixModel.genusFreeEnergy, PowerSeries.coeff_mk, freeEnergyGenusCoeff_zero,
    genusExpansionCoeff]
  apply limUnder_of_eventually_eq
  refine Eventually.of_forall fun N => ?_
  simp only [Fin.sum_univ_one, Fin.val_zero, h0]
  simp only [size_scale, logVandermonde_scale, Nat.cast_zero, Nat.cast_one, mul_zero,
    mul_one, sub_zero, sub_self, zpow_zero, zpow_two, one_mul]
  ring

/-- `V₁'(x) = -i x²`, `V₂'(y) = -i y²`, saddle points `(0, 0)`, `(i, i)`, fillings `(1, 1)`; the
Vandermonde constant is `((i - 0)(i - 0))^{n₀ n₁} = (-1)^{n₀ n₁}`. -/
abbrev iModel : TwoMatrixModel where
  numer₁ := Polynomial.C (-I) * Polynomial.X ^ 2
  denom₁ := 1
  numer₂ := Polynomial.C (-I) * Polynomial.X ^ 2
  denom₂ := 1
  coprime₁ := isCoprime_one_right
  coprime₂ := isCoprime_one_right
  d := 2
  saddleX := ![0, I]
  saddleY := ![0, I]
  saddle_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [I_ne_zero, eq_comm (a := (0 : ℂ))]
  denom₁_ne := fun _ => by simp
  denom₂_ne := fun _ => by simp
  saddle₁ := fun i => by fin_cases i <;> simp [pow_two]
  saddle₂ := fun i => by fin_cases i <;> simp [pow_two]
  nondegenerate := fun i => by
    simp only [ratTaylorCoeff_one, Polynomial.taylor_coeff_one]
    fin_cases i
    · simp [Polynomial.derivative_mul]
    · simp [Polynomial.derivative_mul]; ring_nf; norm_num [I_pow_four]
  filling := ![1, 1]

theorem iModel_size (N : ℕ) : ((iModel.scaleFilling N).size : ℂ) = 2 * N := by
  have h : (iModel.scaleFilling N).size = N * 1 + N * 1 := by
    show ∑ i : Fin 2, N * (![1, 1] : Fin 2 → ℕ) i = N * 1 + N * 1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h]
  push_cast
  ring

/-- The branch of `B₀` at fillings `(N, N)`: `-N² (ln i + ln i) = -N² π i`. -/
theorem iModel_logVandermonde_scale (N : ℕ) :
    (-∑ i, ∑ j, if j < i then
        (((iModel.scaleFilling N).filling i * (iModel.scaleFilling N).filling j : ℕ) : ℂ) *
          (log (iModel.saddleX i - iModel.saddleX j) +
            log (iModel.saddleY i - iModel.saddleY j)) else 0) =
      -((N : ℂ) ^ 2 * (π * I)) := by
  show (-∑ i : Fin 2, ∑ j : Fin 2, if j < i then
      (((N * (![1, 1] : Fin 2 → ℕ) i * (N * ![1, 1] j) : ℕ)) : ℂ) *
        (log ((![0, I] : Fin 2 → ℂ) i - ![0, I] j) + log ((![0, I] : Fin 2 → ℂ) i - ![0, I] j))
      else 0) = _
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, if_neg (lt_irrefl (0 : Fin 2)),
    if_neg (show ¬ (1 : Fin 2) < 0 by decide), if_pos (show (0 : Fin 2) < 1 by decide),
    if_neg (lt_irrefl (1 : Fin 2))]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, log_I]
  push_cast
  ring

/-- For `iModel` the `T⁰` term of `F_2MM^{(0)}` is
`-(n₀n₁/n²)(ln(X₁-X₀) + ln(Y₁-Y₀)) = -(1/4)(ln i + ln i) = -iπ/4`, although `Z₀ = (-1)^{N²}`. -/
theorem genusFreeEnergy_iModel_zero :
    PowerSeries.coeff 0 (iModel.genusFreeEnergy 0) = -(1 / 4) * (log I + log I) := by
  rw [TwoMatrixModel.genusFreeEnergy, PowerSeries.coeff_mk, freeEnergyGenusCoeff_zero,
    genusExpansionCoeff, log_I]
  apply limUnder_of_eventually_eq
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN
  simp only [iModel_size, iModel_logVandermonde_scale, Fin.sum_univ_zero, sub_zero,
    Nat.cast_zero, mul_zero, zero_sub, zpow_neg, zpow_two]
  field_simp
  ring

/-- For `iModel` the `T⁰` term of `F_2MM^{(1)}` is `0`. -/
theorem genusFreeEnergy_iModel_one : PowerSeries.coeff 0 (iModel.genusFreeEnergy 1) = 0 := by
  have h0 := genusFreeEnergy_iModel_zero
  rw [TwoMatrixModel.genusFreeEnergy, PowerSeries.coeff_mk, freeEnergyGenusCoeff_zero] at h0
  rw [TwoMatrixModel.genusFreeEnergy, PowerSeries.coeff_mk, freeEnergyGenusCoeff_zero,
    genusExpansionCoeff]
  apply limUnder_of_eventually_eq
  refine Eventually.of_forall fun N => ?_
  simp only [Fin.sum_univ_one, Fin.val_zero, h0]
  simp only [iModel_size, iModel_logVandermonde_scale, log_I, Nat.cast_zero, Nat.cast_one,
    mul_zero, mul_one, sub_zero, sub_self, zpow_zero, zpow_two, one_mul]
  ring

theorem genusExpansionCoeff_zero_right (n : ℕ → ℂ) (g : ℕ) :
    genusExpansionCoeff n (fun _ => 0) g = 0 := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    rw [genusExpansionCoeff]
    have hs : ∀ N, (∑ h : Fin g, n N ^ (2 - 2 * ((h : ℕ) : ℤ)) *
        genusExpansionCoeff n (fun _ => 0) h) = 0 := fun N =>
      Finset.sum_eq_zero fun h _ => by rw [ih h h.isLt, mul_zero]
    simp only [hs, sub_zero, mul_zero]
    exact tendsto_const_nhds.limUnder_eq

/-- With every filling empty there are no entry variables, so `Z_2MM = 1`. -/
theorem partitionFunction_of_filling_eq_zero (m : TwoMatrixModel) (h : ∀ i, m.filling i = 0) :
    m.partitionFunction = 1 := by
  have hsize : m.size = 0 := Finset.sum_eq_zero fun i _ => h i
  have : IsEmpty m.Var := ⟨fun v => by have := v.2.2.1.isLt; have := h v.1; omega⟩
  have hL : laplacian m.propagator = 0 := by simp [laplacian]
  ext k
  rw [TwoMatrixModel.partitionFunction, TwoMatrixModel.formalIntegral, PowerSeries.coeff_mk,
    Finset.sum_eq_single 0 (fun l _ hl => by simp [TwoMatrixModel.integralCoeff, hsize, hl])
      (by simp)]
  simp only [TwoMatrixModel.integralCoeff, wickMoment, hL, hsize, add_zero, pow_zero, mul_one,
    Nat.factorial_zero, Nat.cast_one, div_one, one_mul, PowerSeries.coeff_one]
  rcases k with _ | k
  · simp only [pow_zero, Module.End.one_apply, Nat.factorial_zero, Nat.cast_one, inv_one,
      constantCoeff_vandermonde, h, mul_zero, mul_one, ite_self, Finset.prod_const_one, if_true]
  · simp [zero_pow (Nat.succ_ne_zero k)]

/-- Degenerate case: with every filling `n_i = 0`, `Z_2MM = 1`, `F_2MM = 0` and every `B_{k,g}`
is `0` (the `k = 0` branch vanishes with the fillings). -/
theorem freeEnergyGenusCoeff_of_filling_eq_zero (m : TwoMatrixModel) (h : ∀ i, m.filling i = 0)
    (k g : ℕ) : m.freeEnergyGenusCoeff k g = 0 := by
  have hN : ∀ N, ∀ i, (m.scaleFilling N).filling i = 0 := fun N i => by
    simp [TwoMatrixModel.scaleFilling, h i]
  have hF : ∀ N, (m.scaleFilling N).freeEnergy = 0 := fun N => by
    rw [TwoMatrixModel.freeEnergy, partitionFunction_of_filling_eq_zero _ (hN N)]
    ext j
    simp only [formalNegLog, PowerSeries.coeff_mk, map_one, inv_one, mul_one, sub_self,
      Complex.log_one, neg_zero, map_zero]
    split_ifs
    · rfl
    · exact Finset.sum_eq_zero fun i hi => by
        rw [zero_pow (by have := (Finset.mem_Icc.mp hi).1; omega), map_zero, mul_zero]
  have hs : (fun N => if k = 0 then
      -∑ i, ∑ j, if j < i then
        (((m.scaleFilling N).filling i * (m.scaleFilling N).filling j : ℕ) : ℂ) *
          (log (m.saddleX i - m.saddleX j) + log (m.saddleY i - m.saddleY j)) else 0
      else PowerSeries.coeff k (m.scaleFilling N).freeEnergy) = fun _ => 0 := by
    funext N
    simp [hN N, hF N]
  rw [TwoMatrixModel.freeEnergyGenusCoeff, hs, genusExpansionCoeff_zero_right]

end RandomMatrix.TwoMatrixModel.FreeEnergySanity

namespace TopologicalRecursion.ExchangedSanity

/-- The identity chart of `ℂ` is a square-root chart of `z ↦ z²` at `0`. -/
def sqChart : SimpleBranchChart (X := ℂ) (fun z : ℂ => z ^ 2) 0 where
  chart := OpenPartialHomeomorph.refl ℂ
  mem_maximalAtlas := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)
    rwa [chartAt_self_eq] at this
  mem_source := by simp
  map_base := by simp
  neg_mem_target := by simp
  eq_sq := by simp

theorem extChart_comp (f : ℂ → ℂ) (p : ℂ) : f ∘ (extChartAt 𝓘(ℂ) p).symm = f := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem extChart_self (p : ℂ) : extChartAt 𝓘(ℂ) p p = p := by
  rw [extChartAt_model_space_eq_id]; rfl

theorem residue_eq_of_eq_div {f : ℂ → ℂ} {c : ℂ} (h : ∀ z, z ≠ 0 → f z = c / z) :
    residue f 0 = c := by
  unfold residue
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr : 0 < r := hr
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  rw [circleIntegral.integral_congr hr.le (g := fun z => c * (z - 0)⁻¹) fun z hz => by
      show f z = c * (z - 0)⁻¹
      rw [h z (Metric.ne_of_mem_sphere hz hr.ne'), sub_zero, div_eq_mul_inv]]
  rw [circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
  rw [mul_comm c, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]

/-- `Res_{z→0} (a/z³ + h(z)/z) = h(0)` for `h` holomorphic near `0`: a pole of order three
whose `z⁻²` term vanishes. -/
theorem residue_eq_of_cube {f h : ℂ → ℂ} {a : ℂ} {R : ℝ} (hR : 0 < R)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 R))
    (hf : ∀ z, z ≠ 0 → ‖z‖ < R → f z = a / z ^ 3 + h z / z) : residue f 0 = h 0 := by
  unfold residue
  apply Filter.Tendsto.limUnder_eq
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 ∧ ‖z‖ < R := fun z hz => by
    have hz' : ‖z‖ = r := by simpa using hz
    refine ⟨fun h0 => ?_, hz' ▸ hr.2⟩
    rw [h0, norm_zero] at hz'
    exact hr.1.ne hz'
  have hc1 : ContinuousOn (fun z : ℂ => a * (z - 0) ^ (-3 : ℤ)) (Metric.sphere 0 r) := by
    refine continuousOn_const.mul (ContinuousOn.zpow₀ (by fun_prop) _ fun z hz => ?_)
    exact Or.inl (by simpa using (hsph z hz).1)
  have hc2 : ContinuousOn (fun z : ℂ => (z - 0)⁻¹ • h z) (Metric.sphere 0 r) := by
    have hi : ContinuousOn (fun z : ℂ => (z - 0)⁻¹) (Metric.sphere 0 r) :=
      ContinuousOn.inv₀ (f := fun z : ℂ => z - 0) (by fun_prop) fun z hz => by
        simpa using (hsph z hz).1
    exact hi.smul (hh.continuousOn.mono fun z hz => by simpa using (hsph z hz).2)
  rw [circleIntegral.integral_congr hr.1.le
      (g := fun z => a * (z - 0) ^ (-3 : ℤ) + (z - 0)⁻¹ • h z) fun z hz => by
      show f z = a * (z - 0) ^ (-3 : ℤ) + (z - 0)⁻¹ • h z
      rw [hf z (hsph z hz).1 (hsph z hz).2, sub_zero, smul_eq_mul,
        (by norm_num : (-3 : ℤ) = -((3 : ℕ) : ℤ)), zpow_neg, zpow_natCast]
      ring]
  rw [circleIntegral.integral_add (hc1.circleIntegrable hr.1.le) (hc2.circleIntegrable hr.1.le),
    circleIntegral.integral_const_mul,
    circleIntegral.integral_sub_zpow_of_ne (by norm_num : (-3 : ℤ) ≠ -1),
    (hh.mono (Metric.closedBall_subset_ball hr.2)).circleIntegral_sub_inv_smul
      (Metric.mem_ball_self hr.1), mul_zero, zero_add, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hπ, one_mul]

theorem deriv_sq (p : ℂ) : deriv (fun z : ℂ => z ^ 2) p = 2 * p := by simp

theorem deriv_three_mul (p : ℂ) : deriv (fun z : ℂ => 3 * z) p = 3 := by
  simp

theorem extChart_symm_apply (p z : ℂ) : (extChartAt 𝓘(ℂ) p).symm z = z := by
  rw [extChartAt_model_space_eq_id]; rfl

/-- `1/(z - w)²` is analytic in `(z, w)` off the diagonal. -/
theorem analyticAt_inv_sq_sub {p q : ℂ} (hpq : p ≠ q) :
    AnalyticAt ℂ (fun u : ℂ × ℂ => ((u.1 - u.2) ^ 2)⁻¹) (p, q) :=
  ((analyticAt_fst.sub analyticAt_snd).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.2 hpq))

/-- On `ℂ`, a kernel `b` against `dx ⊗ dx` that is `dz dw/(z - w)²` wherever `dx ≠ 0` has the
double pole of `SpectralCurve.bergman_diag`, with finite part `h = 0`. -/
theorem plane_bergman_diag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ}
    (hb : ∀ z w : ℂ, z ≠ w → deriv x z ≠ 0 → deriv x w ≠ 0 →
      b z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹) (q : ℂ) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) q q, extChartAt 𝓘(ℂ) q q), u.1 ≠ u.2 →
        deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) q).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 =
              ((u.1 - u.2) ^ 2)⁻¹ + h u := by
  refine ⟨fun _ => 0, analyticAt_const, Eventually.of_forall fun u hne h1 h2 => ?_⟩
  rw [extChart_comp] at h1 h2 ⊢
  rw [extChart_symm_apply, extChart_symm_apply, add_zero]
  exact hb _ _ hne h1 h2

/-- On `ℂ`, the same kernel has no pole off the diagonal (`SpectralCurve.bergman_offDiag`): there
it is `h = 1/(z - w)²` itself. -/
theorem plane_bergman_offDiag {x : ℂ → ℂ} {b : ℂ → ℂ → ℂ}
    (hb : ∀ z w : ℂ, z ≠ w → deriv x z ≠ 0 → deriv x w ≠ 0 →
      b z w * deriv x z * deriv x w = ((z - w) ^ 2)⁻¹) (p q : ℂ) (hpq : p ≠ q) :
    ∃ h : ℂ × ℂ → ℂ, AnalyticAt ℂ h (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q) ∧
      ∀ᶠ u in 𝓝 (extChartAt 𝓘(ℂ) p p, extChartAt 𝓘(ℂ) q q),
        deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 ≠ 0 →
          deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 ≠ 0 →
            b ((extChartAt 𝓘(ℂ) p).symm u.1) ((extChartAt 𝓘(ℂ) q).symm u.2) *
                deriv (x ∘ (extChartAt 𝓘(ℂ) p).symm) u.1 *
                deriv (x ∘ (extChartAt 𝓘(ℂ) q).symm) u.2 = h u := by
  refine ⟨fun u => ((u.1 - u.2) ^ 2)⁻¹, ?_, ?_⟩
  · rw [extChart_self, extChart_self]
    exact analyticAt_inv_sq_sub hpq
  · rw [extChart_self, extChart_self]
    have hne : ∀ᶠ u : ℂ × ℂ in 𝓝 (p, q), u.1 - u.2 ≠ 0 :=
      (continuous_fst.sub continuous_snd).continuousAt.eventually_ne (sub_ne_zero.2 hpq)
    filter_upwards [hne] with u hu h1 h2
    rw [extChart_comp] at h1 ⊢
    rw [extChart_comp] at h2 ⊢
    rw [extChart_symm_apply, extChart_symm_apply]
    exact hb _ _ (sub_ne_zero.1 hu) h1 h2

/-- The kernel of the sphere on `x = 3z`, written against `dx ⊗ dx`, is `dz dw/(z - w)²`. -/
theorem line_kernel_mul_deriv (z w : ℂ) (hne : z ≠ w)
    (_h1 : deriv (fun z : ℂ => 3 * z) z ≠ 0) (_h2 : deriv (fun z : ℂ => 3 * z) w ≠ 0) :
    1 / (9 * (z - w) ^ 2) * deriv (fun z : ℂ => 3 * z) z * deriv (fun z : ℂ => 3 * z) w =
      ((z - w) ^ 2)⁻¹ := by
  rw [deriv_three_mul, deriv_three_mul]
  have h3 : z - w ≠ 0 := sub_ne_zero.2 hne
  field_simp; norm_num

/-- The kernel of the sphere on `x = z²`, written against `dx ⊗ dx`, is `dz dw/(z - w)²`
wherever `dx ≠ 0`. -/
theorem sq_kernel_mul_deriv (z w : ℂ) (hne : z ≠ w)
    (h1 : deriv (fun z : ℂ => z ^ 2) z ≠ 0) (h2 : deriv (fun z : ℂ => z ^ 2) w ≠ 0) :
    1 / (4 * z * w * (z - w) ^ 2) * deriv (fun z : ℂ => z ^ 2) z *
      deriv (fun z : ℂ => z ^ 2) w = ((z - w) ^ 2)⁻¹ := by
  simp only [deriv_sq] at h1 h2 ⊢
  have hz : z ≠ 0 := fun h => h1 (by rw [h, mul_zero])
  have hw : w ≠ 0 := fun h => h2 (by rw [h, mul_zero])
  have h3 : z - w ≠ 0 := sub_ne_zero.2 hne
  field_simp
  ring

/-- The branch point `0` of `z ↦ z²`, with the identity chart, and the second function
`z ↦ 3z`: holomorphic at `0` in that chart, with derivative `3`. -/
def sqBranch : SimpleBranchPoints (X := ℂ) (fun z : ℂ => z ^ 2) (fun z : ℂ => 3 * z) Unit where
  point _ := 0
  point_injective _ _ _ := rfl
  mem_range_point p := by
    rw [extChart_comp, extChart_self, deriv_sq]
    constructor
    · rintro ⟨_, rfl⟩; exact ⟨analyticAt_id.pow 2, by simp⟩
    · rintro ⟨-, h⟩
      have : p = 0 := by simpa using h
      exact ⟨(), this.symm⟩
  chart _ := sqChart
  analyticAt_branchPoint _ := by
    show AnalyticAt ℂ (fun z : ℂ => 3 * z) 0
    fun_prop
  deriv_branchPoint_ne_zero _ := by
    show deriv (fun z : ℂ => 3 * z) 0 ≠ 0
    rw [deriv_three_mul]
    norm_num

/-- Non-instance: the critical point `0` of `z ↦ z²` cannot be left out, whatever the second
function. -/
theorem isEmpty_simpleBranchPoints_sq (g : ℂ → ℂ) :
    IsEmpty (SimpleBranchPoints (X := ℂ) (fun z : ℂ => z ^ 2) g Empty) := by
  refine ⟨fun B => ?_⟩
  have h := (B.mem_range_point 0).2 (by
    rw [extChart_comp, extChart_self, deriv_sq]; exact ⟨analyticAt_id.pow 2, by simp⟩)
  obtain ⟨j, _⟩ := h
  exact j.elim

/-- Non-instance: `z ↦ 3z` has no critical point, so no branch point, whatever the second
function. -/
theorem isEmpty_simpleBranchPoints_linear (g : ℂ → ℂ) :
    IsEmpty (SimpleBranchPoints (X := ℂ) (fun z : ℂ => 3 * z) g Unit) := by
  refine ⟨fun B => ?_⟩
  have h := (B.mem_range_point (B.point ())).1 ⟨(), rfl⟩
  rw [extChart_comp, extChart_self, deriv_three_mul] at h
  norm_num at h

/-- Failing case (teeth of `deriv_branchPoint_ne_zero`): the second function equal to the first.
In the square-root coordinate at a branch point `b_j` of `f`, `f` itself is `f(b_j) + z̃_j²`,
whose derivative at `0` is `0`; so `SimpleBranchPoints f f J` has no branch point at all. -/
theorem isEmpty_of_simpleBranchPoints_self {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {f : X → ℂ} {J : Type*} (b : SimpleBranchPoints f f J) : IsEmpty J := by
  refine ⟨fun j => b.deriv_branchPoint_ne_zero j ?_⟩
  have ht : (b.chart j).chart.target ∈ 𝓝 (0 : ℂ) := by
    have h0 := (b.chart j).chart.open_target.mem_nhds
      ((b.chart j).chart.map_source (b.chart j).mem_source)
    rwa [(b.chart j).map_base] at h0
  have h : f ∘ (b.chart j).chart.symm =ᶠ[𝓝 0] fun w : ℂ => f (b.point j) + w ^ 2 := by
    filter_upwards [ht] with w hw
    show f ((b.chart j).chart.symm w) = f (b.point j) + w ^ 2
    rw [(b.chart j).eq_sq _ ((b.chart j).chart.map_target hw), (b.chart j).chart.right_inv hw]
  have hd : HasDerivAt (fun w : ℂ => f (b.point j) + w ^ 2) 0 0 :=
    ((hasDerivAt_pow 2 (0 : ℂ)).const_add (f (b.point j))).congr_deriv (by norm_num)
  rw [h.deriv_eq, hd.deriv]

/-- Failing case: `x = y = z²` on `ℂ`. The four conditions on `y` alone hold for the point `0`
with the identity chart (they are those of `sqBranch`), and `x'(b) = 0` there
(`deriv_sq_sqChart`): (C-2) would take `ln 0` and (C-1) would divide by `x(q) − x(q̃) = 0`.
No index type carries such data. -/
theorem isEmpty_simpleBranchPoints_sq_sq (J : Type*) :
    IsEmpty (SimpleBranchPoints (X := ℂ) (fun z : ℂ => z ^ 2) (fun z : ℂ => z ^ 2) J) := by
  refine ⟨fun B => ?_⟩
  have hJ : IsEmpty J := isEmpty_of_simpleBranchPoints_self B
  obtain ⟨j, _⟩ := (B.mem_range_point 0).2 (by
    rw [extChart_comp, extChart_self, deriv_sq]; exact ⟨analyticAt_id.pow 2, by simp⟩)
  exact hJ.elim j

/-- The quantity that fails at `x = y = z²`: in the identity chart at `0`, `x'(0) = 0`. -/
theorem deriv_sq_sqChart : deriv ((fun z : ℂ => z ^ 2) ∘ sqChart.chart.symm) 0 = 0 := by
  show deriv (fun z : ℂ => z ^ 2) 0 = 0
  rw [deriv_sq, mul_zero]

/-- `x = 3z`, `y = z²` on `ℂ`; `x` has no branch points; `B = dz dw/(z - w)²`, against
`dx ⊗ dx`: `1/(9 (z - w)²)`. -/
def lineCurve : SpectralCurve ℂ Empty where
  x z := 3 * z
  y z := z ^ 2
  meromorphicAt_x p := by
    rw [extChart_comp, extChart_self]; exact (analyticAt_const.mul analyticAt_id).meromorphicAt
  meromorphicAt_y p := by
    rw [extChart_comp, extChart_self]; exact (analyticAt_id.pow 2).meromorphicAt
  branchPoint := Empty.elim
  branchPoint_injective i := i.elim
  mem_range_branchPoint p := by
    rw [extChart_comp, extChart_self, deriv_three_mul]
    constructor
    · rintro ⟨i, _⟩; exact i.elim
    · rintro ⟨-, h⟩; norm_num at h
  branchChart i := i.elim
  analyticAt_y_branchPoint i := i.elim
  deriv_y_branchPoint_ne_zero i := i.elim
  bergman a b := 1 / (9 * (a - b) ^ 2)
  bergman_symm a b := by rw [show (b - a) ^ 2 = (a - b) ^ 2 by ring]
  bergman_diag := plane_bergman_diag (x := fun z : ℂ => 3 * z)
    (b := fun a b : ℂ => 1 / (9 * (a - b) ^ 2)) line_kernel_mul_deriv
  bergman_offDiag := plane_bergman_offDiag (x := fun z : ℂ => 3 * z)
    (b := fun a b : ℂ => 1 / (9 * (a - b) ^ 2)) line_kernel_mul_deriv
  genus := 0
  holomorphicForm j := j.elim0
  holomorphicForm_analytic j := j.elim0
  primitive _ := 0
  hasDerivAt_primitive i := i.elim

/-- `lineCurve` with `x` and `y` exchanged: `x = z²`, `y = 3z`, branch point `0`, `Φ = 2z³`. -/
def swapCurve : SpectralCurve ℂ Unit where
  x z := z ^ 2
  y z := 3 * z
  meromorphicAt_x p := by
    rw [extChart_comp, extChart_self]; exact (analyticAt_id.pow 2).meromorphicAt
  meromorphicAt_y p := by
    rw [extChart_comp, extChart_self]; exact (analyticAt_const.mul analyticAt_id).meromorphicAt
  branchPoint _ := 0
  branchPoint_injective _ _ _ := rfl
  mem_range_branchPoint p := sqBranch.mem_range_point p
  branchChart _ := sqChart
  analyticAt_y_branchPoint _ := by
    show AnalyticAt ℂ (fun z : ℂ => 3 * z) 0
    fun_prop
  deriv_y_branchPoint_ne_zero _ := by
    show deriv (fun z : ℂ => 3 * z) 0 ≠ 0
    rw [deriv_three_mul]
    norm_num
  bergman a b := 1 / (4 * a * b * (a - b) ^ 2)
  bergman_symm a b := by rw [show (b - a) ^ 2 = (a - b) ^ 2 by ring]; ring
  bergman_diag := plane_bergman_diag (x := fun z : ℂ => z ^ 2)
    (b := fun a b : ℂ => 1 / (4 * a * b * (a - b) ^ 2)) sq_kernel_mul_deriv
  bergman_offDiag := plane_bergman_offDiag (x := fun z : ℂ => z ^ 2)
    (b := fun a b : ℂ => 1 / (4 * a * b * (a - b) ^ 2)) sq_kernel_mul_deriv
  genus := 0
  holomorphicForm j := j.elim0
  holomorphicForm_analytic j := j.elim0
  primitive z := 2 * z ^ 3
  hasDerivAt_primitive _ := Eventually.of_forall fun z => by
    show HasDerivAt (fun z : ℂ => 2 * z ^ 3) (3 * z * (2 * z)) z
    refine ((hasDerivAt_pow 3 z).const_mul (2 : ℂ)).congr_deriv ?_
    rw [show (3 - 1 : ℕ) = 2 from rfl]; push_cast; ring

/-- On `x = 3z`, `y = z²`, `F̂^{(1)} = -½ ln τ_B^y - (1/24) ln 3` (`x' = 3` at `b = 0`). -/
theorem exchangedFreeEnergyOne_lineCurve (τ : ℂ) :
    lineCurve.exchangedFreeEnergyOne sqBranch τ = -(1 / 2) * log τ - (1 / 24) * log 3 := by
  have hd : ∀ j, deriv (lineCurve.x ∘ (sqBranch.chart j).chart.symm) 0 = 3 := fun _ =>
    deriv_three_mul 0
  simp only [SpectralCurve.exchangedFreeEnergyOne, hd, Finset.prod_const, Finset.card_univ,
    Fintype.card_unit, pow_one]

/-- Agreement: `F̂^{(1)}` of `x = 3z`, `y = z²` is `F̄^{(1)}` of the exchanged curve `x = z²`,
`y = 3z` (Eq. (4-15) with `x` and `y` swapped). -/
theorem exchangedFreeEnergyOne_eq_swap (τ F₀ : ℂ) :
    lineCurve.exchangedFreeEnergyOne sqBranch τ = swapCurve.unmodifiedFreeEnergy τ F₀ 1 := by
  rw [exchangedFreeEnergyOne_lineCurve]
  have hd : ∀ i, deriv (swapCurve.y ∘ (swapCurve.branchChart i).chart.symm) 0 = 3 := fun _ =>
    deriv_three_mul 0
  simp only [SpectralCurve.unmodifiedFreeEnergy, hd, Finset.prod_const, Finset.card_univ,
    Fintype.card_unit, pow_one]

/-- The kernel of the sphere on `x = 3z` integrated along the segment from `-z` to `z`:
`∫_{-1}^{1} dx(sz)/(9 (p - s z)²) = 2/(3 (p² - z²))`, for `p` off the segment. -/
theorem integral_lineKernel (z p : ℂ) (hz : z ≠ 0)
    (hzp : ∀ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → (s : ℂ) * z ≠ p) :
    ∫ s in (-1 : ℝ)..1, 1 / (9 * (p - (s : ℂ) * z) ^ 2) * 3 = 2 / (3 * (p ^ 2 - z ^ 2)) := by
  have h1 : p - z ≠ 0 := sub_ne_zero.2 fun e => hzp 1 (by norm_num) (by simp [e])
  have h2 : p + z ≠ 0 := fun e => hzp (-1) (by norm_num) (by push_cast; linear_combination -e)
  have h3 : p ^ 2 - z ^ 2 ≠ 0 := by
    rw [show p ^ 2 - z ^ 2 = (p - z) * (p + z) by ring]; exact mul_ne_zero h1 h2
  have hne : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, p - (s : ℂ) * z ≠ 0 := fun s hs =>
    sub_ne_zero.2 (Ne.symm
      (hzp s (by simpa [Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 by norm_num)] using hs)))
  have hderiv : ∀ s ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt
      (fun s : ℝ => 1 / (3 * z) * (p - (s : ℂ) * z)⁻¹)
      (1 / (9 * (p - (s : ℂ) * z) ^ 2) * 3) s := by
    intro s hs
    have hd := ((((hasDerivAt_id (s : ℂ)).mul_const z).const_sub p).inv (hne s hs)).const_mul
      (1 / (3 * z))
    refine (hd.comp_ofReal).congr_deriv ?_
    have := hne s hs
    simp only [id]
    field_simp; ring
  have hint : IntervalIntegrable (fun s : ℝ => 1 / (9 * (p - (s : ℂ) * z) ^ 2) * 3)
      MeasureTheory.volume (-1) 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    refine (continuousOn_const.div (by fun_prop) fun s hs => ?_).mul continuousOn_const
    have := hne s hs
    simp [this]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have e1 : p - ((1 : ℝ) : ℂ) * z = p - z := by push_cast; ring
  have e2 : p - ((-1 : ℝ) : ℂ) * z = p + z := by push_cast; ring
  show 1 / (3 * z) * (p - ((1 : ℝ) : ℂ) * z)⁻¹ - 1 / (3 * z) * (p - ((-1 : ℝ) : ℂ) * z)⁻¹ =
    2 / (3 * (p ^ 2 - z ^ 2))
  rw [e1, e2]
  field_simp
  ring

/-- On `x = 3z`, `y = z²` with the kernel of the sphere, the integrand is
`z · 2/(3 (p² - z²)) / (2 · 6z · 2z) · (-1/(4z²)) = -1/(144 z³ (p² - z²))`
`= -1/(144 p² z³) - 1/(144 p² (p² - z²) z)`, so `Ŵ_1^{(1)}(p) = 1/(144 p⁴)` against `dx(p)`. -/
theorem exchangedOnePointOne_lineCurve (p : ℂ) (hp : p ≠ 0) :
    lineCurve.exchangedOnePointOne sqBranch p = 1 / (144 * p ^ 4) := by
  have hx : ∀ j, lineCurve.x ∘ (sqBranch.chart j).chart.symm = fun z => 3 * z := fun _ => rfl
  have hs : ∀ j (z : ℂ), (sqBranch.chart j).chart.symm z = z := fun _ _ => rfl
  have hB : ∀ a b : ℂ, lineCurve.bergman a b = 1 / (9 * (a - b) ^ 2) := fun _ _ => rfl
  have hxz : ∀ z : ℂ, lineCurve.x z = 3 * z := fun _ => rfl
  simp only [SpectralCurve.exchangedOnePointOne, hx, deriv_three_mul, hs, hB, hxz,
    Finset.univ_unique, Finset.sum_singleton]
  have hR : 0 < ‖p‖ := norm_pos_iff.2 hp
  have hnz : ∀ z : ℂ, ‖z‖ < ‖p‖ → p - z ≠ 0 ∧ p + z ≠ 0 := fun z hz =>
    ⟨fun e => by
        have e' : p = z := by linear_combination e
        rw [e'] at hz
        exact lt_irrefl _ hz,
      fun e => by
        have e' : p = -z := by linear_combination e
        rw [e', norm_neg] at hz
        exact lt_irrefl _ hz⟩
  set h : ℂ → ℂ := fun z => -1 / (144 * p ^ 2 * (p ^ 2 - z ^ 2)) with hh
  have hdiff : DifferentiableOn ℂ h (Metric.ball 0 ‖p‖) := by
    intro z hz
    have hz' : ‖z‖ < ‖p‖ := by simpa using hz
    obtain ⟨a, b⟩ := hnz z hz'
    have h4 : p ^ 2 - z ^ 2 ≠ 0 := by
      rw [show p ^ 2 - z ^ 2 = (p - z) * (p + z) by ring]; exact mul_ne_zero a b
    apply DifferentiableAt.differentiableWithinAt
    simp only [hh]
    fun_prop (disch := simp [hp, h4])
  suffices H : ∀ f : ℂ → ℂ,
      (∀ z, z ≠ 0 → ‖z‖ < ‖p‖ → f z = -1 / (144 * p ^ 2) / z ^ 3 + h z / z) →
        -residue f 0 = 1 / (144 * p ^ 4) by
    apply H
    intro z hz0 hz
    obtain ⟨h1, h2⟩ := hnz z hz
    have hzp : ∀ s : ℝ, s ∈ Set.Icc (-1 : ℝ) 1 → (s : ℂ) * z ≠ p := fun s hs he => by
      have : ‖(s : ℂ) * z‖ ≤ ‖z‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 hs)
      rw [he] at this
      exact lt_irrefl _ (this.trans_lt hz)
    have h3 : p ^ 2 - z ^ 2 ≠ 0 := by
      rw [show p ^ 2 - z ^ 2 = (p - z) * (p + z) by ring]; exact mul_ne_zero h1 h2
    have h5 : z - -z ≠ 0 := by
      intro e; apply hz0; linear_combination e / 2
    have h6 : (3 * z - 3 * -z : ℂ) ≠ 0 := by
      intro e; apply hz0; linear_combination e / 6
    rw [integral_lineKernel z p hz0 hzp, hh]
    field_simp
    ring
  intro f hf
  rw [residue_eq_of_cube hR hdiff hf, hh]
  show -(-1 / (144 * p ^ 2 * (p ^ 2 - 0 ^ 2))) = 1 / (144 * p ^ 4)
  rw [show (144 * p ^ 2 * (p ^ 2 - 0 ^ 2) : ℂ) = 144 * p ^ 4 by ring, neg_div, neg_neg]

section Generic

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X]
  {ι : Type*} (S : SpectralCurve X ι)

/-- Degenerate case: if `y` has no branch points, `F̂^{(1)} = -½ ln τ_B^y`. -/
theorem exchangedFreeEnergyOne_of_isEmpty (b : SimpleBranchPoints S.y S.x Empty) (τ : ℂ) :
    S.exchangedFreeEnergyOne b τ = -(1 / 2) * log τ := by
  simp [SpectralCurve.exchangedFreeEnergyOne]

/-- Degenerate case: if `y` has no branch points, `Ŵ_1^{(1)} = 0`. -/
theorem exchangedOnePointOne_of_isEmpty (b : SimpleBranchPoints S.y S.x Empty) (p : X) :
    S.exchangedOnePointOne b p = 0 := by
  simp [SpectralCurve.exchangedOnePointOne]

/-- The product whose logarithm (C-2) takes is not `0`: every `x'(b_j) ≠ 0`. -/
theorem prod_deriv_branchPoint_ne_zero {J : Type*} [Fintype J] (b : SimpleBranchPoints S.y S.x J) :
    ∏ j, deriv (S.x ∘ (b.chart j).chart.symm) 0 ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun j _ => b.deriv_branchPoint_ne_zero j

end Generic

/-- `y = z²` on the first sheet, `y = z² + 1` on the second. -/
def twoSheets : ℂ ⊕ ℂ → ℂ := Sum.elim (fun z => z ^ 2) (fun z => z ^ 2 + 1)

/-- The two branch points of `twoSheets`: `inl 0` and `inr 0`. -/
def twoSheetsPoint : Bool → ℂ ⊕ ℂ
  | false => Sum.inl 0
  | true => Sum.inr 0

theorem twoSheets_comp_inl : twoSheets ∘ Sum.inl = fun z : ℂ => z ^ 2 := rfl

theorem twoSheets_comp_inr : twoSheets ∘ Sum.inr = fun z : ℂ => z ^ 2 + 1 := rfl

theorem chartAt_inl_apply (z w : ℂ) : chartAt ℂ (Sum.inl z : ℂ ⊕ ℂ) (Sum.inl w) = w := by
  rw [sum_chartAt_inl_apply, chartAt_self_eq]
  rfl

theorem chartAt_inr_apply (z w : ℂ) : chartAt ℂ (Sum.inr z : ℂ ⊕ ℂ) (Sum.inr w) = w := by
  rw [sum_chartAt_inr_apply, chartAt_self_eq]
  rfl

theorem chartAt_inl_symm_apply (z w : ℂ) :
    (chartAt ℂ (Sum.inl z : ℂ ⊕ ℂ)).symm w = Sum.inl w := by
  rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_symm,
    chartAt_self_eq]
  rfl

theorem chartAt_inr_symm_apply (z w : ℂ) :
    (chartAt ℂ (Sum.inr z : ℂ ⊕ ℂ)).symm w = Sum.inr w := by
  rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_symm,
    chartAt_self_eq]
  rfl

theorem chartAt_inl_source (z : ℂ) :
    (chartAt ℂ (Sum.inl z : ℂ ⊕ ℂ)).source = Set.range Sum.inl := by
  rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_source,
    chartAt_self_eq]
  simp

theorem chartAt_inr_source (z : ℂ) :
    (chartAt ℂ (Sum.inr z : ℂ ⊕ ℂ)).source = Set.range Sum.inr := by
  rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_source,
    chartAt_self_eq]
  simp

theorem chartAt_inl_target (z : ℂ) : (chartAt ℂ (Sum.inl z : ℂ ⊕ ℂ)).target = Set.univ := by
  rw [ChartedSpace.sum_chartAt_inl, OpenPartialHomeomorph.lift_openEmbedding_target,
    chartAt_self_eq]
  simp

theorem chartAt_inr_target (z : ℂ) : (chartAt ℂ (Sum.inr z : ℂ ⊕ ℂ)).target = Set.univ := by
  rw [ChartedSpace.sum_chartAt_inr, OpenPartialHomeomorph.lift_openEmbedding_target,
    chartAt_self_eq]
  simp

theorem extChartAt_inl_symm (z : ℂ) :
    ⇑(extChartAt 𝓘(ℂ) (Sum.inl z : ℂ ⊕ ℂ)).symm = Sum.inl := by
  funext w
  rw [extChartAt_coe_symm]
  simp [chartAt_inl_symm_apply]

theorem extChartAt_inr_symm (z : ℂ) :
    ⇑(extChartAt 𝓘(ℂ) (Sum.inr z : ℂ ⊕ ℂ)).symm = Sum.inr := by
  funext w
  rw [extChartAt_coe_symm]
  simp [chartAt_inr_symm_apply]

theorem extChartAt_inl_self (z : ℂ) :
    extChartAt 𝓘(ℂ) (Sum.inl z : ℂ ⊕ ℂ) (Sum.inl z) = z := by
  rw [extChartAt_coe]
  simp [chartAt_self_eq]

theorem extChartAt_inr_self (z : ℂ) :
    extChartAt 𝓘(ℂ) (Sum.inr z : ℂ ⊕ ℂ) (Sum.inr z) = z := by
  rw [extChartAt_coe]
  simp [chartAt_self_eq]

theorem deriv_sq_add_one (z : ℂ) : deriv (fun w : ℂ => w ^ 2 + 1) z = 2 * z := by
  simp

/-- The first sheet's own chart is a square-root chart of `twoSheets` at `inl 0`. -/
def inlChart : SimpleBranchChart twoSheets (Sum.inl 0) where
  chart := chartAt ℂ (Sum.inl (0 : ℂ))
  mem_maximalAtlas := IsManifold.chart_mem_maximalAtlas _
  mem_source := mem_chart_source ℂ _
  map_base := chartAt_inl_apply 0 0
  neg_mem_target _ _ := by rw [chartAt_inl_target]; exact Set.mem_univ _
  eq_sq q hq := by
    rw [chartAt_inl_source] at hq
    obtain ⟨w, rfl⟩ := hq
    rw [chartAt_inl_apply]
    simp [twoSheets]

/-- The second sheet's own chart is a square-root chart of `twoSheets` at `inr 0`. -/
def inrChart : SimpleBranchChart twoSheets (Sum.inr 0) where
  chart := chartAt ℂ (Sum.inr (0 : ℂ))
  mem_maximalAtlas := IsManifold.chart_mem_maximalAtlas _
  mem_source := mem_chart_source ℂ _
  map_base := chartAt_inr_apply 0 0
  neg_mem_target _ _ := by rw [chartAt_inr_target]; exact Set.mem_univ _
  eq_sq q hq := by
    rw [chartAt_inr_source] at hq
    obtain ⟨w, rfl⟩ := hq
    rw [chartAt_inr_apply]
    simp only [twoSheets, Sum.elim_inr]
    ring

/-- The second function of the two-sheet model: `x = 3z` on each sheet. -/
def twoSheetsX : ℂ ⊕ ℂ → ℂ := Sum.elim (fun z => 3 * z) (fun z => 3 * z)

theorem twoSheetsX_comp_inlChart : twoSheetsX ∘ inlChart.chart.symm = fun w : ℂ => 3 * w := by
  funext w
  show twoSheetsX ((chartAt ℂ (Sum.inl (0 : ℂ) : ℂ ⊕ ℂ)).symm w) = 3 * w
  rw [chartAt_inl_symm_apply]
  rfl

theorem twoSheetsX_comp_inrChart : twoSheetsX ∘ inrChart.chart.symm = fun w : ℂ => 3 * w := by
  funext w
  show twoSheetsX ((chartAt ℂ (Sum.inr (0 : ℂ) : ℂ ⊕ ℂ)).symm w) = 3 * w
  rw [chartAt_inr_symm_apply]
  rfl

/-- The branch points `inl 0`, `inr 0` of `twoSheets` on `ℂ ⊕ ℂ`, each with its sheet's chart:
a model with two distinct simple branch points and distinct critical values `0`, `1`; the second
function `twoSheetsX` is holomorphic in each chart with derivative `3` at the branch point. -/
def twoSheetsBranch : SimpleBranchPoints twoSheets twoSheetsX Bool where
  point := twoSheetsPoint
  point_injective a b h := by
    cases a <;> cases b <;> simp_all [twoSheetsPoint]
  mem_range_point p := by
    cases p with
    | inl z =>
      rw [extChartAt_inl_symm, extChartAt_inl_self, twoSheets_comp_inl]
      constructor
      · rintro ⟨b, hb⟩
        cases b <;> simp [twoSheetsPoint] at hb
        subst hb
        exact ⟨analyticAt_id.pow 2, by simp⟩
      · rintro ⟨-, h⟩
        have hz : z = 0 := by simpa using h
        exact ⟨false, by simp [twoSheetsPoint, hz]⟩
    | inr z =>
      rw [extChartAt_inr_symm, extChartAt_inr_self, twoSheets_comp_inr, deriv_sq_add_one]
      constructor
      · rintro ⟨b, hb⟩
        cases b <;> simp [twoSheetsPoint] at hb
        subst hb
        exact ⟨(analyticAt_id.pow 2).add analyticAt_const, by simp⟩
      · rintro ⟨-, h⟩
        have hz : z = 0 := by simpa using h
        exact ⟨true, by simp [twoSheetsPoint, hz]⟩
  chart
    | false => inlChart
    | true => inrChart
  analyticAt_branchPoint
    | false => by
      show AnalyticAt ℂ (twoSheetsX ∘ inlChart.chart.symm) 0
      rw [twoSheetsX_comp_inlChart]
      fun_prop
    | true => by
      show AnalyticAt ℂ (twoSheetsX ∘ inrChart.chart.symm) 0
      rw [twoSheetsX_comp_inrChart]
      fun_prop
  deriv_branchPoint_ne_zero
    | false => by
      show deriv (twoSheetsX ∘ inlChart.chart.symm) 0 ≠ 0
      rw [twoSheetsX_comp_inlChart, deriv_three_mul]
      norm_num
    | true => by
      show deriv (twoSheetsX ∘ inrChart.chart.symm) 0 ≠ 0
      rw [twoSheetsX_comp_inrChart, deriv_three_mul]
      norm_num

/-- In the two-sheet model `x'(b_j) = 3` at both branch points. -/
theorem twoSheetsBranch_deriv (j : Bool) :
    deriv (twoSheetsX ∘ (twoSheetsBranch.chart j).chart.symm) 0 = 3 := by
  cases j
  · show deriv (twoSheetsX ∘ inlChart.chart.symm) 0 = 3
    rw [twoSheetsX_comp_inlChart, deriv_three_mul]
  · show deriv (twoSheetsX ∘ inrChart.chart.symm) 0 = 3
    rw [twoSheetsX_comp_inrChart, deriv_three_mul]

/-- The two branch points have the distinct critical values `0` and `1`. -/
theorem twoSheets_point_values :
    twoSheets (twoSheetsBranch.point false) = 0 ∧ twoSheets (twoSheetsBranch.point true) = 1 := by
  simp [twoSheetsBranch, twoSheetsPoint, twoSheets]

/-- The conjugate point on the first sheet: `q̃ = inl (-z)` for `q = inl z`. -/
theorem inlChart_conj (w : ℂ) : inlChart.conj (Sum.inl w) = Sum.inl (-w) := by
  show (chartAt ℂ (Sum.inl (0 : ℂ) : ℂ ⊕ ℂ)).symm
    (-(chartAt ℂ (Sum.inl (0 : ℂ) : ℂ ⊕ ℂ) (Sum.inl w))) = Sum.inl (-w)
  rw [chartAt_inl_apply, chartAt_inl_symm_apply]

/-- The source's first fact about `q̃` (Appendix C.1, after Eq. (C-2)): `y(q̃) = y(q)`. -/
theorem twoSheets_conj (w : ℂ) :
    twoSheets ((twoSheetsBranch.chart false).conj (Sum.inl w)) = twoSheets (Sum.inl w) := by
  change twoSheets (inlChart.conj (Sum.inl w)) = twoSheets (Sum.inl w)
  rw [inlChart_conj]
  simp [twoSheets]

end TopologicalRecursion.ExchangedSanity

end

namespace TwoMatrixModelFreeEnergySanity

open Filter Topology Manifold RandomMatrix TopologicalRecursion MvPolynomial
open scoped ContDiff
open RandomMatrix.TwoMatrixModel.FreeEnergySanity (limUnder_of_eventually_eq ratTaylorCoeff_one)

/-- If `n(N) → ∞` and eventually `f(N) = a n(N)² + b`, the genus expansion of `f` in `n` has the
coefficients `a, b, 0, 0, …`. -/
lemma genusExpansionCoeff_of_eventually_quadratic (n f : ℕ → ℂ) (a b : ℂ)
    (hn0 : ∀ᶠ N in atTop, n N ≠ 0) (hn : Tendsto (fun N => (n N)⁻¹) atTop (𝓝 0))
    (hf : ∀ᶠ N in atTop, f N = a * n N ^ 2 + b) (g : ℕ) :
    genusExpansionCoeff n f g = if g = 0 then a else if g = 1 then b else 0 := by
  induction g using Nat.strong_induction_on with
  | _ g ih =>
    rw [genusExpansionCoeff]
    have hs : ∀ N, (∑ h : Fin g, n N ^ (2 - 2 * ((h : ℕ) : ℤ)) * genusExpansionCoeff n f h) =
        ∑ h ∈ Finset.range g, n N ^ (2 - 2 * (h : ℤ)) *
          (if h = 0 then a else if h = 1 then b else 0) := fun N => by
      rw [← Fin.sum_univ_eq_sum_range (fun h => n N ^ (2 - 2 * (h : ℤ)) *
        (if h = 0 then a else if h = 1 then b else 0)) g]
      exact Finset.sum_congr rfl fun h _ => by rw [ih h h.isLt]
    simp only [hs]
    match g with
    | 0 =>
      apply Filter.Tendsto.limUnder_eq
      have h := ((hn.pow 2).const_mul b).const_add a
      rw [zero_pow two_ne_zero, mul_zero, add_zero] at h
      refine h.congr' ?_
      filter_upwards [hn0, hf] with N hN hfN
      simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Nat.cast_zero, mul_zero, zero_sub,
        zpow_neg, zpow_two, hfN]
      field_simp
    | 1 =>
      apply limUnder_of_eventually_eq
      filter_upwards [hf] with N hfN
      rw [Finset.sum_range_one, hfN]
      simp only [Nat.cast_zero, Nat.cast_one, mul_zero, mul_one, sub_zero, sub_self, zpow_zero,
        zpow_two, one_mul, if_true]
      simp
      ring
    | g + 2 =>
      apply limUnder_of_eventually_eq
      filter_upwards [hf] with N hfN
      have h2 : (∑ h ∈ Finset.range (g + 2), n N ^ (2 - 2 * (h : ℤ)) *
          (if h = 0 then a else if h = 1 then b else 0)) = a * n N ^ 2 + b := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_eq_zero]
        · simp
          ring
        · intro h _
          simp
      rw [h2, hfN, sub_self, mul_zero]
      simp

/-- The total size of `m.scaleFilling N` is `N` times that of `m`. -/
lemma size_scaleFilling (m : TwoMatrixModel) (N : ℕ) : (m.scaleFilling N).size = N * m.size := by
  show ∑ i : Fin m.d, N * m.filling i = N * ∑ i : Fin m.d, m.filling i
  rw [Finset.mul_sum]

lemma eventually_size_scaleFilling_ne_zero (m : TwoMatrixModel) (hm : m.size ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ((m.scaleFilling N).size : ℂ) ≠ 0 := by
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [size_scaleFilling]
  exact Nat.cast_ne_zero.2 (Nat.mul_ne_zero hN hm)

lemma tendsto_inv_size_scaleFilling (m : TwoMatrixModel) :
    Tendsto (fun N : ℕ => ((m.scaleFilling N).size : ℂ)⁻¹) atTop (𝓝 0) := by
  have h := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).mul_const ((m.size : ℂ)⁻¹)
  rw [zero_mul] at h
  refine h.congr fun N => ?_
  rw [size_scaleFilling, Nat.cast_mul, mul_inv]

lemma laplacian_apply {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (p : MvPolynomial σ ℂ) :
    laplacian G p = ∑ u, ∑ v, G u v • pderiv u (pderiv v p) := by
  simp only [laplacian, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.coe_comp,
    Derivation.coeFn_coe, Function.comp_apply]

/-- The symmetric bilinear form `Γ(p, q) = Σ_{u,v} (G_uv + G_vu) ∂_u p ∂_v q`. -/
noncomputable def contraction {σ : Type*} [Fintype σ] (G : σ → σ → ℂ)
    (p q : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ u, ∑ v, (G u v + G v u) • (pderiv u p * pderiv v q)

lemma laplacian_mul {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (p q : MvPolynomial σ ℂ) :
    laplacian G (p * q) = laplacian G p * q + p * laplacian G q + contraction G p q := by
  have h : ∑ u, ∑ v, G u v • (pderiv v p * pderiv u q) =
      ∑ u, ∑ v, G v u • (pderiv u p * pderiv v q) := Finset.sum_comm
  simp only [laplacian_apply, contraction, pderiv_mul, map_add, Finset.sum_add_distrib, smul_add,
    Finset.sum_mul, Finset.mul_sum, add_smul, smul_mul_assoc, mul_smul_comm, h]
  ring

lemma laplacian_X {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (a : σ) : laplacian G (X a) = 0 := by
  classical
  simp only [laplacian_apply, pderiv_X, Pi.single_apply, apply_ite, Derivation.map_one_eq_zero,
    map_zero, ite_self, smul_zero, Finset.sum_const_zero]

lemma laplacian_C {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (c : ℂ) : laplacian G (C c) = 0 := by
  simp only [laplacian_apply, derivation_C, map_zero, smul_zero, Finset.sum_const_zero]

lemma contraction_mul_left {σ : Type*} [Fintype σ] (G : σ → σ → ℂ)
    (p₁ p₂ q : MvPolynomial σ ℂ) :
    contraction G (p₁ * p₂) q = p₁ * contraction G p₂ q + p₂ * contraction G p₁ q := by
  simp only [contraction, pderiv_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_C_mul]
  ring

lemma contraction_mul_right {σ : Type*} [Fintype σ] (G : σ → σ → ℂ)
    (p q₁ q₂ : MvPolynomial σ ℂ) :
    contraction G p (q₁ * q₂) = q₁ * contraction G p q₂ + q₂ * contraction G p q₁ := by
  simp only [contraction, pderiv_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_C_mul]
  ring

lemma contraction_add_left {σ : Type*} [Fintype σ] (G : σ → σ → ℂ)
    (p₁ p₂ q : MvPolynomial σ ℂ) :
    contraction G (p₁ + p₂) q = contraction G p₁ q + contraction G p₂ q := by
  simp only [contraction, map_add, add_mul, smul_add, Finset.sum_add_distrib]

lemma contraction_add_right {σ : Type*} [Fintype σ] (G : σ → σ → ℂ)
    (p q₁ q₂ : MvPolynomial σ ℂ) :
    contraction G p (q₁ + q₂) = contraction G p q₁ + contraction G p q₂ := by
  simp only [contraction, map_add, mul_add, smul_add, Finset.sum_add_distrib]

lemma contraction_X_X {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (a b : σ) :
    contraction G (X a) (X b) = C (G a b + G b a) := by
  classical
  simp [contraction, pderiv_X, Pi.single_apply, smul_eq_C_mul]

lemma contraction_C_left {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (c : ℂ)
    (q : MvPolynomial σ ℂ) : contraction G (C c) q = 0 := by
  simp [contraction]

lemma contraction_C_right {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (p : MvPolynomial σ ℂ)
    (c : ℂ) : contraction G p (C c) = 0 := by
  simp [contraction]

/-- Wick's formula for four variables: `Δ²(x_a x_b x_c x_d)` is twice the sum over the three
pairings of the symmetrised propagators. -/
lemma constantCoeff_laplacian_sq_X4 {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (a b c d : σ) :
    constantCoeff ((laplacian G ^ 2) (X a * X b * X c * X d)) =
      2 * ((G a b + G b a) * (G c d + G d c) + (G a c + G c a) * (G b d + G d b) +
        (G a d + G d a) * (G b c + G c b)) := by
  rw [pow_two, Module.End.mul_apply]
  simp only [laplacian_mul, laplacian_X, laplacian_C, contraction_mul_left, contraction_mul_right,
    contraction_X_X, contraction_C_left, contraction_C_right, contraction_add_left,
    contraction_add_right, map_add, map_mul, constantCoeff_C, mul_zero, zero_mul, add_zero,
    zero_add]
  ring

/-- The substitution `x_u ↦ 2 x_u`; it multiplies a homogeneous polynomial of degree `d` by
`2 ^ d`. -/
noncomputable def scaleTwo (σ : Type*) : MvPolynomial σ ℂ →ₐ[ℂ] MvPolynomial σ ℂ :=
  aeval fun u => C 2 * X u

lemma scaleTwo_X {σ : Type*} (u : σ) : scaleTwo σ (X u) = C 2 * X u := by
  simp [scaleTwo]

lemma pderiv_scaleTwo {σ : Type*} (u : σ) (p : MvPolynomial σ ℂ) :
    pderiv u (scaleTwo σ p) = C 2 * scaleTwo σ (pderiv u p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleTwo]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]
  | mul_X p v hp =>
    simp only [map_mul, pderiv_mul, hp, map_add, scaleTwo_X, pderiv_X, pderiv_C, zero_mul,
      zero_add, Pi.single_apply]
    split_ifs <;> simp <;> ring

lemma laplacian_scaleTwo {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (p : MvPolynomial σ ℂ) :
    laplacian G (scaleTwo σ p) = C 4 * scaleTwo σ (laplacian G p) := by
  simp only [laplacian_apply, pderiv_scaleTwo, pderiv_C, zero_mul, zero_add, pderiv_mul,
    map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_assoc, ← C_mul]
  norm_num

lemma laplacian_pow_scaleTwo {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (k : ℕ)
    (p : MvPolynomial σ ℂ) :
    (laplacian G ^ k) (scaleTwo σ p) = C (4 ^ k) * scaleTwo σ ((laplacian G ^ k) p) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, Module.End.mul_apply, laplacian_scaleTwo, ← smul_eq_C_mul,
      map_smul, ih, smul_eq_C_mul, ← mul_assoc, ← C_mul, pow_succ, mul_comm (4 : ℂ)]

lemma constantCoeff_scaleTwo {σ : Type*} (p : MvPolynomial σ ℂ) :
    constantCoeff (scaleTwo σ p) = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [scaleTwo]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp [scaleTwo]

/-- `Tr (M_i - X_i)⁴` as a sum of products of four entry variables. -/
lemma trace_entryMatrix_pow_four (m : TwoMatrixModel) (i : Fin m.d) :
    ((m.entryMatrix false i) ^ 4).trace = ∑ a, ∑ d, ∑ c, ∑ b,
      (X ⟨i, false, a, b⟩ * X ⟨i, false, b, c⟩ * X ⟨i, false, c, d⟩ * X ⟨i, false, d, a⟩ :
        MvPolynomial m.Var ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pow_succ, pow_zero, one_mul, Matrix.mul_apply,
    TwoMatrixModel.entryMatrix, Matrix.of_apply, Finset.sum_mul]

/-- The propagator `⟨A_ab A_cd⟩ = g δ_ad δ_bc` of one block. -/
lemma propagator_false (m : TwoMatrixModel) (i : Fin m.d) (a b c d : Fin (m.filling i)) :
    m.propagator ⟨i, false, a, b⟩ ⟨i, false, c, d⟩ =
      if a = d ∧ b = c then
        ((m.size : ℂ) * (m.hess false i * m.hess true i - 1))⁻¹ * m.hess true i else 0 := by
  simp only [TwoMatrixModel.propagator, true_and, Fin.val_inj, if_true, Bool.not_false]

/-- The three Wick pairings of `A_ab A_bc A_cd A_da` for the propagator `g δ_ad δ_bc`. -/
lemma wick_pairings_aux {α : Type*} [DecidableEq α] (g : ℂ) (a b c d : α) :
    2 * (((if a = c ∧ b = b then g else 0) + (if b = b ∧ c = a then g else 0)) *
          ((if c = a ∧ d = d then g else 0) + (if d = d ∧ a = c then g else 0)) +
        ((if a = d ∧ b = c then g else 0) + (if c = b ∧ d = a then g else 0)) *
          ((if b = a ∧ c = d then g else 0) + (if d = c ∧ a = b then g else 0)) +
        ((if a = a ∧ b = d then g else 0) + (if d = b ∧ a = a then g else 0)) *
          ((if b = d ∧ c = c then g else 0) + (if c = c ∧ d = b then g else 0))) =
      8 * g ^ 2 * ((if a = c then 1 else 0) +
        (if b = c then if c = d then if d = a then 1 else 0 else 0 else 0) +
        (if b = d then 1 else 0)) := by
  rcases eq_or_ne a c with rfl | h1 <;> rcases eq_or_ne b d with rfl | h2 <;>
    rcases eq_or_ne a b with rfl | h3 <;>
    simp_all [eq_comm] <;> try ring_nf
  intro hbc hcd _
  exact absurd (hbc.trans hcd) h2

lemma sum_pairings_aux (n : ℕ) :
    (∑ a : Fin n, ∑ d : Fin n, ∑ c : Fin n, ∑ b : Fin n, (((if a = c then 1 else 0) +
        (if b = c then if c = d then if d = a then 1 else 0 else 0 else 0) +
        (if b = d then 1 else 0)) : ℂ)) = 2 * (n : ℂ) ^ 3 + n := by
  simp [Finset.sum_add_distrib]
  ring

/-- `⟨Tr A⁴⟩ = g² (2n³ + n)`: the two planar pairings and the one pairing of genus one. -/
lemma wick_trace_pow_four (m : TwoMatrixModel) (i : Fin m.d) :
    constantCoeff ((laplacian m.propagator ^ 2) ((m.entryMatrix false i) ^ 4).trace) =
      8 * (((m.size : ℂ) * (m.hess false i * m.hess true i - 1))⁻¹ * m.hess true i) ^ 2 *
        (2 * (m.filling i : ℂ) ^ 3 + m.filling i) := by
  have key : ∀ a d c b : Fin (m.filling i),
      constantCoeff ((laplacian m.propagator ^ 2)
        (X ⟨i, false, a, b⟩ * X ⟨i, false, b, c⟩ * X ⟨i, false, c, d⟩ * X ⟨i, false, d, a⟩ :
          MvPolynomial m.Var ℂ)) =
      8 * (((m.size : ℂ) * (m.hess false i * m.hess true i - 1))⁻¹ * m.hess true i) ^ 2 *
        ((if a = c then 1 else 0) +
          (if b = c then if c = d then if d = a then 1 else 0 else 0 else 0) +
          (if b = d then 1 else 0)) := by
    intro a d c b
    rw [constantCoeff_laplacian_sq_X4]
    repeat rw [propagator_false]
    exact wick_pairings_aux _ a b c d
  rw [trace_entryMatrix_pow_four]
  simp only [map_sum, key]
  simp only [← Finset.mul_sum, sum_pairings_aux]

/-- `Tr (M_i - X_i)⁴` is homogeneous of degree `4`. -/
lemma scaleTwo_trace_pow_four (m : TwoMatrixModel) (i : Fin m.d) :
    scaleTwo m.Var ((m.entryMatrix false i) ^ 4).trace =
      C (2 ^ 4) * ((m.entryMatrix false i) ^ 4).trace := by
  rw [trace_entryMatrix_pow_four]
  simp only [map_sum, map_mul, scaleTwo_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
  rw [C_pow]
  ring

/-- The order-`T` term of `F_2MM` when `Z₀ = 1`, `Σ Tr δV = Tr A⁴` and `⟨A_ab A_cd⟩ = δ_ad δ_bc/n`:
`B₁ = 2n² + 1`. The degree count is made for the one polynomial `(Tr A⁴)²` it is needed on:
it is homogeneous of degree `8 ≠ 2 · 3`, so `Δ³` of it has no constant term. -/
lemma coeff_one_freeEnergy_of_quartic (m : TwoMatrixModel) (i : Fin m.d)
    (hV : m.vandermonde = 1)
    (hδ : ∀ K, 4 ≤ K → m.deltaV K = ((m.entryMatrix false i) ^ 4).trace)
    (hg : ((m.size : ℂ) * (m.hess false i * m.hess true i - 1))⁻¹ * m.hess true i =
      (m.size : ℂ)⁻¹)
    (hn : m.filling i = m.size) (h0 : m.size ≠ 0) :
    PowerSeries.coeff 1 m.freeEnergy = 2 * (m.size : ℂ) ^ 2 + 1 := by
  have hs : (m.size : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
  have hone : laplacian m.propagator (1 : MvPolynomial m.Var ℂ) = 0 := by
    simpa only [C_1] using laplacian_C m.propagator 1
  have hZ0 : PowerSeries.constantCoeff m.partitionFunction = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, TwoMatrixModel.partitionFunction,
      TwoMatrixModel.formalIntegral, PowerSeries.coeff_mk]
    simp only [mul_zero, zero_add, Finset.range_one, TwoMatrixModel.integralCoeff, wickMoment,
      mul_inv_rev, hV, one_mul, mul_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero,
      Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, inv_one, Module.End.one_apply,
      map_one]
  have hdeg : constantCoeff ((laplacian m.propagator ^ 3)
      (((m.entryMatrix false i) ^ 4).trace ^ 2)) = 0 := by
    have hp : scaleTwo m.Var (((m.entryMatrix false i) ^ 4).trace ^ 2) =
        C (2 ^ 8) * ((m.entryMatrix false i) ^ 4).trace ^ 2 := by
      rw [map_pow, scaleTwo_trace_pow_four, mul_pow, ← C_pow]
      norm_num
    have h := laplacian_pow_scaleTwo m.propagator 3 (((m.entryMatrix false i) ^ 4).trace ^ 2)
    rw [hp, ← smul_eq_C_mul, map_smul, smul_eq_C_mul] at h
    have h2 := congrArg constantCoeff h
    simp only [map_mul, constantCoeff_C, constantCoeff_scaleTwo] at h2
    have h3 : ((2 : ℂ) ^ 8 - 4 ^ 3) * constantCoeff ((laplacian m.propagator ^ 3)
        (((m.entryMatrix false i) ^ 4).trace ^ 2)) = 0 := by
      rw [sub_mul, h2, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left (by norm_num)
  have e0 : m.integralCoeff (fun _ => 1) 1 0 = 0 := by
    rw [TwoMatrixModel.integralCoeff, wickMoment]
    show (-(m.size : ℂ)) ^ 0 / (Nat.factorial 0 : ℕ) * (((2 : ℂ) ^ 1 * (Nat.factorial 1 : ℕ))⁻¹ *
      constantCoeff ((laplacian m.propagator ^ 1) (m.vandermonde * m.deltaV 2 ^ 0 * 1))) = 0
    simp only [hV, pow_zero, mul_one, pow_one, hone, map_zero, mul_zero]
  have e1 : m.integralCoeff (fun _ => 1) 1 1 = -(2 * (m.size : ℂ) ^ 2 + 1) := by
    rw [TwoMatrixModel.integralCoeff, wickMoment]
    show (-(m.size : ℂ)) ^ 1 / (Nat.factorial 1 : ℕ) * (((2 : ℂ) ^ 2 * (Nat.factorial 2 : ℕ))⁻¹ *
      constantCoeff ((laplacian m.propagator ^ 2) (m.vandermonde * m.deltaV 4 ^ 1 * 1))) = _
    simp only [hV, hδ 4 le_rfl, pow_one, one_mul, mul_one, wick_trace_pow_four, hg, hn]
    norm_num [Nat.factorial]
    field_simp
    ring
  have e2 : m.integralCoeff (fun _ => 1) 1 2 = 0 := by
    rw [TwoMatrixModel.integralCoeff, wickMoment]
    show (-(m.size : ℂ)) ^ 2 / (Nat.factorial 2 : ℕ) * (((2 : ℂ) ^ 3 * (Nat.factorial 3 : ℕ))⁻¹ *
      constantCoeff ((laplacian m.propagator ^ 3) (m.vandermonde * m.deltaV 6 ^ 2 * 1))) = 0
    simp only [hV, hδ 6 (by norm_num), one_mul, mul_one, hdeg, mul_zero]
  have hZ1 : PowerSeries.coeff 1 m.partitionFunction = -(2 * (m.size : ℂ) ^ 2 + 1) := by
    rw [TwoMatrixModel.partitionFunction, TwoMatrixModel.formalIntegral, PowerSeries.coeff_mk]
    show ∑ l ∈ Finset.range 3, _ = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, e0, e1, e2, zero_add,
      add_zero]
  rw [TwoMatrixModel.freeEnergy, formalNegLog, PowerSeries.coeff_mk, if_neg one_ne_zero,
    Finset.Icc_self, Finset.sum_singleton, hZ0]
  simp only [pow_one, Nat.cast_one, div_one, inv_one, map_one, one_mul, map_sub, hZ1, neg_add_rev,
    PowerSeries.coeff_one, one_ne_zero, ↓reduceIte, sub_zero, neg_mul, neg_neg]

/-- The quartic model `V₁(x) = x² + x⁴`, `V₂(y) = y²/2` (`V₁' = 2x + 4x³`, `V₂' = y`) expanded
around the saddle point `(0, 0)`, with filling `n`; integrating out `M₂` leaves the one-matrix
model `½M² + M⁴`. -/
noncomputable def quartic (n : ℕ) : TwoMatrixModel where
  numer₁ := Polynomial.C 2 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 3
  denom₁ := 1
  numer₂ := Polynomial.X
  denom₂ := 1
  coprime₁ := isCoprime_one_right
  coprime₂ := isCoprime_one_right
  d := 1
  saddleX := fun _ => 0
  saddleY := fun _ => 0
  saddle_injective := fun i j _ => Subsingleton.elim i j
  denom₁_ne := fun _ => by simp
  denom₂_ne := fun _ => by simp
  saddle₁ := fun _ => by simp
  saddle₂ := fun _ => by simp
  nondegenerate := fun _ => by
    rw [ratTaylorCoeff_one, ratTaylorCoeff_one, Polynomial.taylor_coeff_one,
      Polynomial.taylor_coeff_one]
    norm_num
  filling := fun _ => n

lemma quartic_scaleFilling (ν N : ℕ) : (quartic ν).scaleFilling N = quartic (N * ν) := rfl

lemma quartic_size (n : ℕ) : (quartic n).size = n := by
  show ∑ _i : Fin 1, n = n
  simp

lemma quartic_hess_false (n : ℕ) (i : Fin (quartic n).d) : (quartic n).hess false i = 2 := by
  show ratTaylorCoeff (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 3) 1 0 1 = 2
  rw [ratTaylorCoeff_one, Polynomial.taylor_zero]
  simp [Polynomial.coeff_X_pow]

lemma quartic_hess_true (n : ℕ) (i : Fin (quartic n).d) : (quartic n).hess true i = 1 := by
  show ratTaylorCoeff Polynomial.X 1 0 1 = 1
  rw [ratTaylorCoeff_one, Polynomial.taylor_zero]
  simp

lemma quartic_deltaVCoeff_false (n : ℕ) (i : Fin (quartic n).d) (k : ℕ) :
    (quartic n).deltaVCoeff false i k = if k = 4 then 1 else 0 := by
  show (if 3 ≤ k then ratTaylorCoeff
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 3) 1 0 (k - 1) / k else 0) = _
  rw [ratTaylorCoeff_one, Polynomial.taylor_zero]
  by_cases hk : k = 4
  · subst hk
    simp [Polynomial.coeff_X_pow]
  · rw [if_neg hk]
    split_ifs with h3
    · have h1 : k - 1 ≠ 1 := by omega
      have h2 : k - 1 ≠ 3 := by omega
      simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, h2, Ne.symm h1]
    · rfl

lemma quartic_deltaVCoeff_true (n : ℕ) (i : Fin (quartic n).d) (k : ℕ) :
    (quartic n).deltaVCoeff true i k = 0 := by
  show (if 3 ≤ k then ratTaylorCoeff Polynomial.X 1 0 (k - 1) / k else 0) = 0
  rw [ratTaylorCoeff_one, Polynomial.taylor_zero]
  split_ifs with h3
  · have h1 : k - 1 ≠ 1 := by omega
    simp [Polynomial.coeff_X, Ne.symm h1]
  · rfl

lemma quartic_vandermonde (n : ℕ) : (quartic n).vandermonde = 1 := by
  unfold TwoMatrixModel.vandermonde
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  rw [if_neg]
  have : j = i := Subsingleton.elim (α := Fin 1) j i
  rw [this]
  exact lt_irrefl i

lemma quartic_deltaV (n K : ℕ) (hK : 4 ≤ K) (i : Fin (quartic n).d) :
    (quartic n).deltaV K = (((quartic n).entryMatrix false i) ^ 4).trace := by
  unfold TwoMatrixModel.deltaV
  rw [Finset.sum_eq_single i (fun j _ hj => absurd (Subsingleton.elim (α := Fin 1) j i) hj)
    (fun h => absurd (Finset.mem_univ i) h)]
  simp only [matPowerSum, quartic_deltaVCoeff_true, quartic_deltaVCoeff_false, zero_smul,
    Finset.sum_const_zero, Matrix.trace_zero, add_zero]
  rw [Finset.sum_eq_single 4 (fun k _ hk => by rw [if_neg hk, zero_smul])
    (fun h => absurd (Finset.mem_range.2 (by omega)) h), if_pos rfl, one_smul]

/-- `B₁ = 2n² + 1` for the quartic model with filling `n ≥ 1`. -/
lemma quartic_coeff_one_freeEnergy (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff 1 (quartic n).freeEnergy = 2 * (n : ℂ) ^ 2 + 1 := by
  have h := coeff_one_freeEnergy_of_quartic (quartic n) (show Fin (quartic n).d from (0 : Fin 1))
    (quartic_vandermonde n) (fun K hK => quartic_deltaV n K hK _)
    (by rw [quartic_hess_false, quartic_hess_true]; norm_num)
    (by rw [quartic_size]; rfl) (by rw [quartic_size]; exact hn)
  rwa [quartic_size] at h

/-- For the quartic model `V₁ = x² + x⁴`, `V₂ = y²/2` expanded around the saddle point `(0, 0)`,
with any filling `ν ≥ 1`, the order-`T` coefficient `B_{1,g}` of `F_2MM^{(g)}` is `2` for `g = 0`,
`1` for `g = 1` and `0` for `g ≥ 2` (one quartic vertex has two planar Wick contractions and one
of genus one, `⟨Tr M⁴⟩ = 2n³ + n`; `2` is the first coefficient of the planar free energy
`E⁽⁰⁾(g) = 2g - 18g² + …` of Brézin–Itzykson–Parisi–Zuber): tests the `k ≥ 1` branch of
`TwoMatrixModel.freeEnergyGenusCoeff`, and that it expands in the total size `n = N ν`.

Normalisation: the values `2`, `1` are the coefficients of `n^{2-2g}`, the normalisation of
`TwoMatrixModel.freeEnergyGenusCoeff`, not the printed `B_{1,g}`, which multiplies
`(n/T)^{2-2g}`. This library's derivation, not a sentence of the page:
`2n² + 1 = (n/T)²·2T² + 1`, so at fixed `ε = T` the printed coefficients would be `2ε²` and `1`.
The page prints no value of `B_{k,g}` for this model. -/
theorem freeEnergyGenusCoeff_one_quartic (ν : ℕ) (hν : ν ≠ 0) (g : ℕ) :
    (quartic ν).freeEnergyGenusCoeff 1 g = if g = 0 then 2 else if g = 1 then 1 else 0 := by
  rw [TwoMatrixModel.freeEnergyGenusCoeff]
  refine genusExpansionCoeff_of_eventually_quadratic _ _ 2 1
    (eventually_size_scaleFilling_ne_zero (quartic ν) (by rw [quartic_size]; exact hν))
    (tendsto_inv_size_scaleFilling (quartic ν)) ?_ g
  filter_upwards [eventually_ne_atTop 0] with N hN
  rw [if_neg one_ne_zero, quartic_scaleFilling, quartic_size,
    quartic_coeff_one_freeEnergy _ (Nat.mul_ne_zero hN hν)]

/-- A chart of the maximal holomorphic atlas of `ℂ` is analytic on its source, and its inverse is
analytic on its target. -/
lemma analyticAt_of_mem_maximalAtlas {e : OpenPartialHomeomorph ℂ ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ) {z : ℂ} (hz : z ∈ e.source) :
    AnalyticAt ℂ e z ∧ AnalyticAt ℂ e.symm (e z) := by
  have hrefl : OpenPartialHomeomorph.refl ℂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω ℂ := by
    have := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (0 : ℂ)
    rwa [chartAt_self_eq] at this
  have h := IsManifold.compatible_of_mem_maximalAtlas hrefl he
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at h
  obtain ⟨h1, h2⟩ := h
  have h1' : ContDiffOn ℂ ω e e.source := by
    simpa [contDiffPregroupoid] using h1
  have h2' : ContDiffOn ℂ ω e.symm e.target := by
    simpa [contDiffPregroupoid] using h2
  rw [contDiffOn_omega_iff_analyticOn e.open_source.uniqueDiffOn,
    e.open_source.analyticOn_iff_analyticOnNhd] at h1'
  rw [contDiffOn_omega_iff_analyticOn e.open_target.uniqueDiffOn,
    e.open_target.analyticOn_iff_analyticOnNhd] at h2'
  exact ⟨h1' z hz, h2' (e z) (e.map_source hz)⟩

/-- On the model space `ℂ`, where the charts `extChartAt 𝓘(ℂ) p` are the identity, the branch
points of `b : SimpleBranchPoints f g J` are in bijection with the critical points of `f` in the
sense of `deriv` (the points where `f` is analytic and `f' = 0`), whatever the second function
`g`: tests `TopologicalRecursion.SimpleBranchPoints` (`point_injective` and both directions of
`mem_range_point`) against Mathlib's `deriv`. -/
theorem simpleBranchPoints_bijOn_critical {J : Type*} (f : ℂ → ℂ) {g : ℂ → ℂ}
    (b : SimpleBranchPoints f g J) :
    Set.BijOn b.point Set.univ {p : ℂ | AnalyticAt ℂ f p ∧ deriv f p = 0} := by
  have key : ∀ p : ℂ, p ∈ Set.range b.point ↔ AnalyticAt ℂ f p ∧ deriv f p = 0 := fun p => by
    have h := b.mem_range_point p
    rwa [extChartAt_model_space_eq_id] at h
  refine ⟨fun j _ => (key _).1 ⟨j, rfl⟩, b.point_injective.injOn, fun p hp => ?_⟩
  obtain ⟨j, rfl⟩ := (key p).2 hp
  exact ⟨j, Set.mem_univ _, rfl⟩

/-- On `ℂ`, every branch point of `b : SimpleBranchPoints f g J` is a nondegenerate critical
point of `f`: `f'(b_j) = 0` and `f''(b_j) ≠ 0`, because `f = f(b_j) + ζ²` in a holomorphic chart
`ζ` with `ζ(b_j) = 0` gives `f''(b_j) = 2 ζ'(b_j)²`: tests the `chart` clause of
`TopologicalRecursion.SimpleBranchPoints` (that the branch points are simple). The two clauses
on the second function `g` are not used. -/
theorem simpleBranchPoints_deriv_deriv_ne_zero {J : Type*} (f : ℂ → ℂ) {g : ℂ → ℂ}
    (b : SimpleBranchPoints f g J) (j : J) :
    deriv f (b.point j) = 0 ∧ deriv (deriv f) (b.point j) ≠ 0 := by
  obtain ⟨hζ, hζs⟩ := analyticAt_of_mem_maximalAtlas (b.chart j).mem_maximalAtlas
    (b.chart j).mem_source
  have hsrc : (b.chart j).chart.source ∈ 𝓝 (b.point j) :=
    (b.chart j).chart.open_source.mem_nhds (b.chart j).mem_source
  have hζ' : deriv (b.chart j).chart (b.point j) ≠ 0 := by
    have h3 := (hζs.differentiableAt.hasDerivAt).comp (b.point j) hζ.differentiableAt.hasDerivAt
    have h4 : ((b.chart j).chart.symm ∘ (b.chart j).chart) =ᶠ[𝓝 (b.point j)] id := by
      filter_upwards [hsrc] with q hq
      exact (b.chart j).chart.left_inv hq
    have h6 := (h3.congr_of_eventuallyEq h4.symm).unique (hasDerivAt_id (b.point j))
    intro h0
    rw [h0, mul_zero] at h6
    exact zero_ne_one h6
  have hf' : deriv f =ᶠ[𝓝 (b.point j)]
      fun q => 2 * (b.chart j).chart q * deriv (b.chart j).chart q := by
    have hev : ∀ᶠ q in 𝓝 (b.point j), f q = f (b.point j) + (b.chart j).chart q ^ 2 := by
      filter_upwards [hsrc] with q hq using (b.chart j).eq_sq q hq
    filter_upwards [hev.eventually_nhds, hζ.eventually_analyticAt] with q hq hqa
    rw [Filter.EventuallyEq.deriv_eq hq]
    have hd : HasDerivAt (fun x => f (b.point j) + (b.chart j).chart x ^ 2)
        (2 * (b.chart j).chart q * deriv (b.chart j).chart q) q := by
      simpa using (hqa.differentiableAt.hasDerivAt.pow 2).const_add (f (b.point j))
    rw [hd.deriv]
  constructor
  · have h0 : deriv f (b.point j) =
        2 * (b.chart j).chart (b.point j) * deriv (b.chart j).chart (b.point j) :=
      hf'.self_of_nhds
    rw [h0, (b.chart j).map_base, mul_zero, zero_mul]
  · have hd : HasDerivAt (fun q => 2 * (b.chart j).chart q * deriv (b.chart j).chart q)
        (2 * deriv (b.chart j).chart (b.point j) * deriv (b.chart j).chart (b.point j) +
          2 * (b.chart j).chart (b.point j) * deriv (deriv (b.chart j).chart) (b.point j))
        (b.point j) :=
      (hζ.differentiableAt.hasDerivAt.const_mul 2).mul hζ.deriv.differentiableAt.hasDerivAt
    rw [hf'.deriv_eq, hd.deriv, (b.chart j).map_base, mul_zero, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hζ') hζ'

/-- Near miss: `z ↦ z³` on `ℂ` admits no `SimpleBranchPoints` structure for any index type and
any second function, since its critical point `0` must be a branch point but is not simple
(`f''(0) = 0`): tests `TopologicalRecursion.SimpleBranchPoints` beside the instance `z ↦ z²`
(`sqBranch`) of the present file. -/
theorem isEmpty_simpleBranchPoints_cube {J : Type*} (g : ℂ → ℂ) :
    IsEmpty (SimpleBranchPoints (fun z : ℂ => z ^ 3) g J) := by
  refine ⟨fun b => ?_⟩
  obtain ⟨j, -, hj⟩ := (simpleBranchPoints_bijOn_critical _ b).surjOn
    (show (0 : ℂ) ∈ {p : ℂ | AnalyticAt ℂ (fun z : ℂ => z ^ 3) p ∧
      deriv (fun z : ℂ => z ^ 3) p = 0} from ⟨analyticAt_id.pow 3, by simp⟩)
  have h := (simpleBranchPoints_deriv_deriv_ne_zero _ b j).2
  rw [hj] at h
  apply h
  have hd : deriv (fun z : ℂ => z ^ 3) = fun z => 3 * z ^ 2 := by
    funext z
    simp
  rw [hd]
  simp

end TwoMatrixModelFreeEnergySanity
