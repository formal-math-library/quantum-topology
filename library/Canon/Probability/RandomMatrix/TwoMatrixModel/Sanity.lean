import Canon.Probability.RandomMatrix.TwoMatrixModel
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.FinCases

noncomputable section

open Finset RandomMatrix ComplementaryLemmas.TwoMatrixModel

namespace RandomMatrix.TwoMatrixModel.Sanity

/-- Agreement: at a polynomial `V'` the Taylor coefficients at `0` are the coefficients. -/
theorem ratTaylorCoeff_one_zero (p : Polynomial ℂ) (j : ℕ) :
    ratTaylorCoeff p 1 0 j = p.coeff j := by
  simp [ratTaylorCoeff, Polynomial.coe_one, Polynomial.coeff_coe]

/-- Characterisation: the `0`-th Taylor coefficient of `p/q` at `x₀` is `p(x₀)/q(x₀)`. -/
theorem ratTaylorCoeff_zero (p q : Polynomial ℂ) (x₀ : ℂ) :
    ratTaylorCoeff p q x₀ 0 = p.eval x₀ / q.eval x₀ := by
  simp only [ratTaylorCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    PowerSeries.constantCoeff_inv]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.taylor_coeff_zero, Polynomial.taylor_coeff_zero, div_eq_mul_inv]

/-- The model `V₁'(x) = x + g x³`, `V₂'(y) = 2y`, saddle point `(0, 0)`, `n = 1`. -/
abbrev quartic (g : ℂ) : TwoMatrixModel where
  numer₁ := Polynomial.X + Polynomial.C g * Polynomial.X ^ 3
  denom₁ := 1
  numer₂ := Polynomial.C 2 * Polynomial.X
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
    rw [ratTaylorCoeff_one_zero, ratTaylorCoeff_one_zero]
    norm_num [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
  filling := fun _ => 1

/-- The variable `A₁₁ = M₁ - X₁` of `quartic g`. -/
abbrev v₀ (g : ℂ) : (quartic g).Var := ⟨0, false, 0, 0⟩

theorem size_quartic (g : ℂ) : (quartic g).size = 1 := by simp [TwoMatrixModel.size]

theorem fin_one_pow_apply {R : Type*} [CommRing R] (A : Matrix (Fin 1) (Fin 1) R) (k : ℕ) :
    (A ^ k) 0 0 = A 0 0 ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_one, ih, pow_succ]

theorem laplacian_apply {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (p : MvPolynomial σ ℂ) :
    laplacian G p = ∑ u, ∑ v, G u v • MvPolynomial.pderiv u (MvPolynomial.pderiv v p) := by
  simp [laplacian, LinearMap.sum_apply]

theorem laplacian_C_mul {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (c : ℂ) (p : MvPolynomial σ ℂ) :
    laplacian G (MvPolynomial.C c * p) = MvPolynomial.C c * laplacian G p := by
  rw [← MvPolynomial.smul_eq_C_mul, map_smul, MvPolynomial.smul_eq_C_mul]

theorem laplacian_one {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) :
    laplacian G (1 : MvPolynomial σ ℂ) = 0 := by
  simp [laplacian_apply]

theorem wickMoment_zero {σ : Type*} [Fintype σ] (G : σ → σ → ℂ) (k : ℕ) :
    wickMoment G k (0 : MvPolynomial σ ℂ) = 0 := by
  simp [wickMoment]

theorem pderiv_X_pow_eq {σ : Type*} [DecidableEq σ] (u v : σ) (k : ℕ) :
    MvPolynomial.pderiv v (MvPolynomial.X u ^ k : MvPolynomial σ ℂ) =
      if v = u then MvPolynomial.C (k : ℂ) * MvPolynomial.X u ^ (k - 1) else 0 := by
  rw [MvPolynomial.pderiv_pow]
  split_ifs with h
  · subst h; rw [MvPolynomial.pderiv_X_self, mul_one, map_natCast]
  · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h), mul_zero]

/-- `Δ_G x_u^n = G_uu n(n-1) x_u^{n-2}`. -/
theorem laplacian_X_pow {σ : Type*} [Fintype σ] [DecidableEq σ] (G : σ → σ → ℂ) (u : σ) (n : ℕ) :
    laplacian G (MvPolynomial.X u ^ n) =
      MvPolynomial.C (G u u * ((n * (n - 1) : ℕ) : ℂ)) * MvPolynomial.X u ^ (n - 2) := by
  rw [laplacian_apply]
  have hin : ∀ w v, v ≠ u → G w v • MvPolynomial.pderiv w
      (MvPolynomial.pderiv v (MvPolynomial.X u ^ n : MvPolynomial σ ℂ)) = 0 := fun w v hv => by
    rw [pderiv_X_pow_eq, if_neg hv, map_zero, smul_zero]
  have hout : ∀ w, w ≠ u → ∑ v, G w v • MvPolynomial.pderiv w
      (MvPolynomial.pderiv v (MvPolynomial.X u ^ n : MvPolynomial σ ℂ)) = 0 := fun w hw =>
    Finset.sum_eq_zero fun v _ => by
      by_cases hv : v = u
      · rw [hv, pderiv_X_pow_eq, if_pos rfl, MvPolynomial.pderiv_C_mul, pderiv_X_pow_eq,
          if_neg hw, mul_zero, smul_zero]
      · exact hin w v hv
  rw [Fintype.sum_eq_single u hout, Fintype.sum_eq_single u (hin u), pderiv_X_pow_eq, if_pos rfl,
    MvPolynomial.pderiv_C_mul, pderiv_X_pow_eq, if_pos rfl, MvPolynomial.smul_eq_C_mul,
    show n - 1 - 1 = n - 2 by omega]
  simp only [Nat.cast_mul, map_mul]
  ring

/-- Wick's theorem in its first nontrivial instance: `⟨x_u⁴⟩ = 3 G_uu²`. -/
theorem wickMoment_X_pow_four {σ : Type*} [Fintype σ] [DecidableEq σ] (G : σ → σ → ℂ) (u : σ)
    (c : ℂ) : wickMoment G 2 (MvPolynomial.C c * MvPolynomial.X u ^ 4) = 3 * c * G u u ^ 2 := by
  have h4 : laplacian G (MvPolynomial.X u ^ 4) =
      MvPolynomial.C (G u u * 12) * MvPolynomial.X u ^ 2 := by
    rw [laplacian_X_pow]; norm_num
  have h2 : laplacian G (MvPolynomial.X u ^ 2) = MvPolynomial.C (G u u * 2) := by
    rw [laplacian_X_pow]; norm_num
  rw [wickMoment, pow_two (laplacian G), Module.End.mul_apply]
  simp only [laplacian_C_mul, h4, h2]
  simp only [← map_mul, MvPolynomial.constantCoeff_C, Nat.factorial_two, Nat.cast_ofNat]
  ring

/-- The Wick moment of a homogeneous polynomial of the wrong degree vanishes: `⟨x_u⁸⟩_{k=3} = 0`. -/
theorem wickMoment_X_pow_eight {σ : Type*} [Fintype σ] [DecidableEq σ] (G : σ → σ → ℂ) (u : σ)
    (c : ℂ) : wickMoment G 3 (MvPolynomial.C c * MvPolynomial.X u ^ 8) = 0 := by
  rw [wickMoment, pow_succ (laplacian G) 2, pow_two (laplacian G), Module.End.mul_apply,
    Module.End.mul_apply]
  simp only [laplacian_C_mul, laplacian_X_pow]
  simp

theorem propagator_quartic_self (g : ℂ) (u : (quartic g).Var) (hu : u.2.1 = false) :
    (quartic g).propagator u u = 2 := by
  simp only [TwoMatrixModel.propagator, hu, TwoMatrixModel.hess, size_quartic,
    ratTaylorCoeff_one_zero]
  norm_num [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]

theorem propagator_v₀ (g : ℂ) : (quartic g).propagator (v₀ g) (v₀ g) = 2 :=
  propagator_quartic_self g _ rfl

theorem vandermonde_quartic (g : ℂ) : (quartic g).vandermonde = 1 := by
  simp [TwoMatrixModel.vandermonde]

theorem deltaVCoeff_quartic_false (g : ℂ) (i : Fin (quartic g).d) (k : ℕ) :
    (quartic g).deltaVCoeff false i k = if k = 4 then g / 4 else 0 := by
  simp only [TwoMatrixModel.deltaVCoeff, ratTaylorCoeff_one_zero, Bool.false_eq_true, if_false]
  by_cases h4 : k = 4
  · subst h4; norm_num [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X]
  · rw [if_neg h4]
    split_ifs with h3
    · have e1 : ¬ 1 = k - 1 := by omega
      have e3 : ¬ k - 1 = 3 := by omega
      simp [Polynomial.coeff_X, e1, e3]
    · rfl

theorem deltaVCoeff_quartic_true (g : ℂ) (i : Fin (quartic g).d) (k : ℕ) :
    (quartic g).deltaVCoeff true i k = 0 := by
  simp only [TwoMatrixModel.deltaVCoeff, ratTaylorCoeff_one_zero, if_true]
  split_ifs with h3
  · have e1 : ¬ 1 = k - 1 := by omega
    simp [Polynomial.coeff_X, e1]
  · rfl

theorem deltaV_quartic (g : ℂ) (K : ℕ) (hK : 4 ≤ K) :
    (quartic g).deltaV K = MvPolynomial.C (g / 4) * MvPolynomial.X (v₀ g) ^ 4 := by
  simp only [TwoMatrixModel.deltaV, Fin.sum_univ_one, matPowerSum, deltaVCoeff_quartic_false,
    deltaVCoeff_quartic_true, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_range,
    Finset.sum_const_zero, Matrix.trace_zero, add_zero]
  rw [if_pos (by omega), Matrix.trace_smul, Matrix.trace_fin_one, fin_one_pow_apply,
    TwoMatrixModel.entryMatrix, Matrix.of_apply, MvPolynomial.smul_eq_C_mul]

theorem deltaV_gauss (K : ℕ) : (quartic 0).deltaV K = 0 := by
  simp [TwoMatrixModel.deltaV, matPowerSum, deltaVCoeff_quartic_false, deltaVCoeff_quartic_true]

theorem integralCoeff_quartic_zero (g : ℂ) :
    (quartic g).integralCoeff (fun _ => 1) 0 0 = 1 := by
  simp [TwoMatrixModel.integralCoeff, wickMoment, vandermonde_quartic]

/-- Degenerate case: the Gaussian model has `Z_2MM = 1` (normalised Gaussian, no classical
factor). -/
theorem partitionFunction_gauss : (quartic 0).partitionFunction = 1 := by
  ext k
  rw [TwoMatrixModel.partitionFunction, TwoMatrixModel.formalIntegral, PowerSeries.coeff_mk,
    PowerSeries.coeff_one, Finset.sum_eq_single 0]
  · rcases k with _ | k
    · exact integralCoeff_quartic_zero 0
    · simp [TwoMatrixModel.integralCoeff, wickMoment, vandermonde_quartic, pow_succ, laplacian_one]
  · intro l _ hl
    rw [TwoMatrixModel.integralCoeff, deltaV_gauss, zero_pow hl, mul_zero, zero_mul,
      wickMoment_zero, mul_zero]
  · intro h; simp at h

theorem partitionFunction_quartic_coeff_zero (g : ℂ) :
    PowerSeries.coeff 0 (quartic g).partitionFunction = 1 := by
  rw [TwoMatrixModel.partitionFunction, TwoMatrixModel.formalIntegral, PowerSeries.coeff_mk]
  simpa using integralCoeff_quartic_zero g

/-- For `V₁' = x + g x³`, `V₂' = 2y`, `Z_2MM = 1 - 3 g T + O(T²)` (`⟨-(n/T) g/4 Tr A⁴⟩`). -/
theorem partitionFunction_quartic_coeff_one (g : ℂ) :
    PowerSeries.coeff 1 (quartic g).partitionFunction = -3 * g := by
  have h0 : (quartic g).integralCoeff (fun _ => 1) 1 0 = 0 := by
    simp [TwoMatrixModel.integralCoeff, wickMoment, vandermonde_quartic, laplacian_one]
  have h1 : (quartic g).integralCoeff (fun _ => 1) 1 1 = -3 * g := by
    rw [TwoMatrixModel.integralCoeff, vandermonde_quartic,
      deltaV_quartic g (2 * (1 + 1)) (by norm_num)]
    simp only [pow_one, one_mul, mul_one, Nat.reduceAdd, wickMoment_X_pow_four, propagator_v₀,
      size_quartic, Nat.factorial_one, Nat.cast_one]
    ring
  have h2 : (quartic g).integralCoeff (fun _ => 1) 1 2 = 0 := by
    rw [TwoMatrixModel.integralCoeff, vandermonde_quartic,
      deltaV_quartic g (2 * (1 + 2)) (by norm_num)]
    simp only [one_mul, mul_one, mul_pow, ← map_pow, ← pow_mul, Nat.reduceAdd, Nat.reduceMul,
      wickMoment_X_pow_eight, mul_zero]
  rw [TwoMatrixModel.partitionFunction, TwoMatrixModel.formalIntegral, PowerSeries.coeff_mk,
    show 2 * 1 + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    h0, h1, h2]
  ring

/-- `B_1 = -Z_1/Z_0 = 3g` for `quartic g` (kills `F = +ln Z`). -/
theorem freeEnergy_quartic_coeff_one (g : ℂ) :
    PowerSeries.coeff 1 (quartic g).freeEnergy = 3 * g := by
  have h0 : PowerSeries.constantCoeff (quartic g).partitionFunction = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, partitionFunction_quartic_coeff_zero]
  rw [TwoMatrixModel.freeEnergy, formalNegLog, PowerSeries.coeff_mk, if_neg one_ne_zero,
    Finset.Icc_self, Finset.sum_singleton, h0, inv_one, map_one, one_mul, pow_one, pow_one,
    map_sub, partitionFunction_quartic_coeff_one, PowerSeries.coeff_one, if_neg one_ne_zero]
  ring

/-- Degenerate case: the Gaussian model has `F_2MM = 0`. -/
theorem freeEnergy_gauss : (quartic 0).freeEnergy = 0 := by
  ext k
  rw [TwoMatrixModel.freeEnergy, formalNegLog, partitionFunction_gauss, PowerSeries.coeff_mk]
  rcases k with _ | k
  · simp
  · simp only [map_one, inv_one, mul_one, sub_self, Nat.add_one_ne_zero, if_false, map_zero]
    exact Finset.sum_eq_zero fun j hj => by
      rw [zero_pow (by simp at hj; omega), map_zero, mul_zero]

/-- `-ln(2(1 + T)) = -ln 2 - T + T²/2 - …`: the `T²` coefficient is `1/2`, which uses the division
by `Z₀ = 2`. -/
theorem formalNegLog_coeff_two :
    PowerSeries.coeff 2 (formalNegLog (PowerSeries.C 2 * (1 + PowerSeries.X))) = 1 / 2 := by
  have hc : PowerSeries.constantCoeff (PowerSeries.C (2 : ℂ) * (1 + PowerSeries.X)) = 2 := by simp
  have hu : PowerSeries.C (2 : ℂ)⁻¹ * (PowerSeries.C 2 * (1 + PowerSeries.X)) - 1 =
      PowerSeries.X := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one, one_mul, add_sub_cancel_left]
  rw [formalNegLog, PowerSeries.coeff_mk, if_neg two_ne_zero, hc, hu,
    show Finset.Icc 1 2 = {1, 2} from rfl, Finset.sum_pair (by norm_num)]
  norm_num [PowerSeries.coeff_X_pow, PowerSeries.coeff_X]

/-- Agreement: `formalNegLog Z` is `-ln Z₀` minus Mathlib's `PowerSeries.log` (`log(1 + X)`)
substituted at `Z/Z₀ - 1`. -/
theorem formalNegLog_eq_log_subst (Z : PowerSeries ℂ) (hZ : PowerSeries.constantCoeff Z ≠ 0) :
    formalNegLog Z = -PowerSeries.C (Complex.log (PowerSeries.constantCoeff Z)) -
      (PowerSeries.log ℂ).subst
        (PowerSeries.C (PowerSeries.constantCoeff Z)⁻¹ * Z - 1) := by
  set u := PowerSeries.C (PowerSeries.constantCoeff Z)⁻¹ * Z - 1 with hu
  have hu0 : PowerSeries.constantCoeff u = 0 := by simp [hu, inv_mul_cancel₀ hZ]
  have hs : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero' hu0
  have hpow : ∀ d k, k < d → PowerSeries.coeff k (u ^ d) = 0 := by
    intro d k hk
    obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.mpr hu0
    rw [hv, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  ext k
  rw [formalNegLog, PowerSeries.coeff_mk, map_sub, map_neg, PowerSeries.coeff_C,
    PowerSeries.coeff_subst' hs, finsum_eq_sum_of_support_subset (s := range (k + 1)) _
      (fun d hd => by
        by_contra h
        simp only [Finset.coe_range, Set.mem_Iio, not_lt] at h
        exact hd (by simp only [hpow d k (by omega), smul_zero]))]
  have hr : range (k + 1) = insert 0 (Icc 1 k) := by ext; simp; omega
  rw [hr, Finset.sum_insert (by simp), PowerSeries.coeff_log, if_pos rfl, zero_smul, zero_add]
  split_ifs with hk
  · subst hk; simp
  · rw [neg_zero, zero_sub, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj0 : j ≠ 0 := by simp at hj; omega
    rw [PowerSeries.coeff_log, if_neg hj0, smul_eq_mul]
    simp only [map_div₀, map_pow, map_neg, map_one, map_natCast]
    ring

/-- The divided difference at a single point is a Taylor coefficient. -/
theorem dividedDifference_of_unique {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    (h : ∀ j, j = i) (z : ι → ℂ) (f : ι → ℕ → ℂ) (k : ι → ℕ) :
    dividedDifference z f k = f i (k i) := by
  have hu : (univ : Finset ι) = {i} := by ext j; simp [h j]
  simp [dividedDifference, hu]

theorem trace_matPowerSum_mul {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℂ R]
    (f g : ℕ → ℂ) (K : ℕ) (A B : Matrix ι ι R) :
    (matPowerSum f K A * matPowerSum g K B).trace =
      ∑ k : Fin (K + 1), ∑ l : Fin (K + 1), (f k * g l) • (A ^ (k : ℕ) * B ^ (l : ℕ)).trace := by
  simp only [matPowerSum, Finset.sum_range, Finset.sum_mul_sum, Matrix.trace_sum,
    smul_mul_smul_comm, Matrix.trace_smul]

/-- The part of `Tr f(M₁) g(M₂)` in a single block is the plain trace. -/
theorem mixedTrace_singleton (m : TwoMatrixModel) (f g : Fin m.d → ℕ → ℂ) (i : Fin m.d) (K : ℕ) :
    mixedTrace m f g {i} K =
      (matPowerSum (f i) K (m.entryMatrix false i) *
        matPowerSum (g i) K (m.entryMatrix true i)).trace := by
  have h (j : ({i} : Finset (Fin m.d))) : j = ⟨i, mem_singleton_self i⟩ :=
    Subtype.ext (mem_singleton.1 j.2)
  let : Unique ({i} : Finset (Fin m.d)) := ⟨⟨_, mem_singleton_self i⟩, h⟩
  rw [trace_matPowerSum_mul, mixedTrace,
    ← (Equiv.funUnique ({i} : Finset (Fin m.d)) (Fin (K + 1))).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← (Equiv.funUnique ({i} : Finset (Fin m.d)) (Fin (K + 1))).symm.sum_comp]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [dividedDifference_of_unique _ h, dividedDifference_of_unique _ h, Fintype.prod_unique]
  rfl

/-- Degenerate case: with a single block the mixed expectation is that of the plain trace. -/
theorem mixedExpectation_of_unique (m : TwoMatrixModel) (i : Fin m.d) (h : ∀ j, j = i)
    (f g : Fin m.d → ℕ → ℂ) (obs : ℕ → MvPolynomial m.Var ℂ) : mixedExpectation m f g obs =
      m.expectation fun K => (matPowerSum (f i) K (m.entryMatrix false i) *
        matPowerSum (g i) K (m.entryMatrix true i)).trace * obs K := by
  have hu : (univ.filter fun S : Finset (Fin m.d) => S.Nonempty) = {{i}} := by
    ext S
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun ⟨j, hj⟩ => ?_, fun h => h ▸ singleton_nonempty i⟩
    ext k
    rw [h k, mem_singleton, ← h j]
    simp [hj]
  rw [mixedExpectation, hu, sum_singleton, card_singleton, Nat.sub_self, pow_zero,
    one_mul]
  simp only [mixedTrace_singleton]

/-- Block `i` of `(V'(y) - V'(M))/(y - M)` to degree `K`, for `M = M₁` (`s = false`) or `M₂`. -/
def divDiffBlock (m : TwoMatrixModel) (s : Bool) (y : ℂ) (i : Fin m.d) (K : ℕ) :=
  matPowerSum (if s then divDiffCoeff m.numer₂ m.denom₂ (m.saddleY i) y
    else divDiffCoeff m.numer₁ m.denom₁ (m.saddleX i) y) K (m.entryMatrix s i)

theorem mixedResolvent_quartic (g x y : ℂ) (obs : ℕ → MvPolynomial (quartic g).Var ℂ) :
    mixedResolvent (quartic g) x y obs = (quartic g).expectation fun K =>
      (∑ i, ((quartic g).resolventBlock x i K * divDiffBlock (quartic g) true y i K).trace) *
        obs K := by
  rw [mixedResolvent,
    mixedExpectation_of_unique (quartic g) 0 fun j => Subsingleton.elim (α := Fin 1) j 0]
  simp only [Fin.sum_univ_one]
  rfl

theorem resolventU_quartic (g x y : ℂ) : (quartic g).resolventU x y =
    PowerSeries.C (x - (quartic g).numer₂.eval y / (quartic g).denom₂.eval y) +
      PowerSeries.X * PowerSeries.C ((quartic g).size : ℂ)⁻¹ * (quartic g).expectation fun K =>
        ∑ i, ((quartic g).resolventBlock x i K * divDiffBlock (quartic g) true y i K).trace := by
  simp only [TwoMatrixModel.resolventU, mixedResolvent_quartic, mul_one]

theorem resolventUTwo_quartic (g x y x' : ℂ) : (quartic g).resolventUTwo x y x' =
    (quartic g).expectation (fun K =>
      (∑ i, ((quartic g).resolventBlock x i K * divDiffBlock (quartic g) true y i K).trace) *
        ∑ i, ((quartic g).resolventBlock x' i K).trace) -
    (quartic g).expectation (fun K =>
      ∑ i, ((quartic g).resolventBlock x i K * divDiffBlock (quartic g) true y i K).trace) *
      (quartic g).expectation fun K => ∑ i, ((quartic g).resolventBlock x' i K).trace := by
  simp only [TwoMatrixModel.resolventUTwo, mixedResolvent_quartic, mul_one]

theorem loopPolynomial_quartic (g x y : ℂ) : (quartic g).loopPolynomial x y =
    PowerSeries.C ((y - (quartic g).numer₁.eval x / (quartic g).denom₁.eval x) *
      (x - (quartic g).numer₂.eval y / (quartic g).denom₂.eval y)) -
      PowerSeries.X * PowerSeries.C ((quartic g).size : ℂ)⁻¹ *
        (quartic g).expectation (fun K => ∑ i, (divDiffBlock (quartic g) false x i K *
          divDiffBlock (quartic g) true y i K).trace) + PowerSeries.X := by
  rw [TwoMatrixModel.loopPolynomial,
    mixedExpectation_of_unique (quartic g) 0 fun j => Subsingleton.elim (α := Fin 1) j 0]
  simp only [Fin.sum_univ_one, mul_one]
  rfl

theorem formalIntegral_gauss_coeff_zero (obs : ℕ → MvPolynomial (quartic 0).Var ℂ) :
    PowerSeries.coeff 0 ((quartic 0).formalIntegral obs) = MvPolynomial.constantCoeff (obs 0) := by
  simp [TwoMatrixModel.formalIntegral, TwoMatrixModel.integralCoeff, wickMoment,
    vandermonde_quartic]

theorem formalIntegral_gauss_coeff_one (obs : ℕ → MvPolynomial (quartic 0).Var ℂ) :
    PowerSeries.coeff 1 ((quartic 0).formalIntegral obs) =
      wickMoment (quartic 0).propagator 1 (obs 2) := by
  simp [TwoMatrixModel.formalIntegral, TwoMatrixModel.integralCoeff, deltaV_gauss,
    vandermonde_quartic, Finset.sum_range_succ, wickMoment_zero]

theorem trace_matPowerSum_fin_one {R : Type*} [CommRing R] [Algebra ℂ R] (w : ℕ → ℂ) (K : ℕ)
    (A : Matrix (Fin 1) (Fin 1) R) :
    (matPowerSum w K A).trace = ∑ k ∈ range (K + 1), w k • A 0 0 ^ k := by
  rw [matPowerSum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.trace_smul, Matrix.trace_fin_one, fin_one_pow_apply]

theorem wick_resolvent_gauss (x : ℂ) :
    wickMoment (quartic 0).propagator 1 (∑ i, ((quartic 0).resolventBlock x i 2).trace) =
      2 / x ^ 3 := by
  rw [Fin.sum_univ_one, TwoMatrixModel.resolventBlock, trace_matPowerSum_fin_one]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, TwoMatrixModel.entryMatrix,
    Matrix.of_apply, wickMoment, pow_one (laplacian (quartic 0).propagator), map_add, map_smul,
    laplacian_X_pow]
  simp [propagator_quartic_self]
  ring

/-- In the Gaussian model `y(x) = x - 2T²/x³ + O(T³)` for `x ≠ 0`, from
`⟨A²⟩ = V₂''/(V₁''V₂''-1) = 2` (kills a sign flip of the resolvent term and the exchange of `V₁''`
and `V₂''` in `⟨A A⟩`). The hypothesis excludes the saddle point `x = X₁ = 0`, the pole of
`1/(x - M₁)`, where the two sides would agree only as `0⁻¹ = 0`; the computation does not use
it. -/
theorem resolventY_gauss_coeff_two (x : ℂ) (_hx : x ≠ 0) :
    PowerSeries.coeff 2 ((quartic 0).resolventY x) = -2 / x ^ 3 := by
  rw [TwoMatrixModel.resolventY, TwoMatrixModel.expectation, partitionFunction_gauss, inv_one,
    mul_one, map_sub, PowerSeries.coeff_C, if_neg two_ne_zero, zero_sub, mul_assoc,
    PowerSeries.coeff_succ_X_mul 1, PowerSeries.coeff_C_mul, formalIntegral_gauss_coeff_one]
  dsimp only
  rw [wick_resolvent_gauss, size_quartic, Nat.cast_one, inv_one, one_mul, neg_div]

/-- In the Gaussian model `U(x, y) = x - 2y + 2T/x + O(T²)` for `x ≠ 0`, `y ≠ 0`
(`(V₂'(y) - V₂'(0))/(y - 0) = 2`). The hypothesis on `x` excludes the saddle point `x = X₁ = 0`,
the pole of `1/(x - M₁)`, where the two sides would agree only as `0⁻¹ = 0`; the computation does
not use it. -/
theorem resolventU_gauss_coeff_one (x y : ℂ) (_hx : x ≠ 0) (hy : y ≠ 0) :
    PowerSeries.coeff 1 ((quartic 0).resolventU x y) = 2 / x := by
  rw [resolventU_quartic, TwoMatrixModel.expectation, partitionFunction_gauss, inv_one,
    mul_one, map_add, PowerSeries.coeff_C, if_neg one_ne_zero, zero_add, mul_assoc,
    PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_C_mul, formalIntegral_gauss_coeff_zero]
  simp [TwoMatrixModel.resolventBlock, divDiffBlock, matPowerSum, divDiffCoeff,
    ratTaylorCoeff_one_zero, size_quartic, hy]
  ring

/-- `U(x, y; x')` is the connected expectation `⟨P Q⟩ - ⟨P⟩⟨Q⟩`, so in the Gaussian model
its `T⁰` coefficient is `0` (kills the plain expectation `⟨P Q⟩`, which gives `2/(x x')` for
`y ≠ 0`). -/
theorem resolventUTwo_gauss_coeff_zero (x y x' : ℂ) :
    PowerSeries.coeff 0 ((quartic 0).resolventUTwo x y x') = 0 := by
  simp only [resolventUTwo_quartic, TwoMatrixModel.expectation, partitionFunction_gauss,
    inv_one, mul_one, map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, formalIntegral_gauss_coeff_zero,
    map_mul, sub_self]

/-- In the Gaussian model the `T¹` coefficient of `E(x, y)` is `-2 + 1 = -1` for
`x, y ≠ 0` (`(V₁'(x) - V₁'(0))/x · (V₂'(y) - V₂'(0))/y = 2`, and the constant `+ T`). -/
theorem loopPolynomial_gauss_coeff_one (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    PowerSeries.coeff 1 ((quartic 0).loopPolynomial x y) = -1 := by
  rw [loopPolynomial_quartic, map_add, PowerSeries.coeff_X, if_pos rfl,
    TwoMatrixModel.expectation, partitionFunction_gauss, inv_one, mul_one, map_sub,
    PowerSeries.coeff_C, if_neg one_ne_zero, zero_sub, mul_assoc, PowerSeries.coeff_succ_X_mul 0,
    PowerSeries.coeff_C_mul, formalIntegral_gauss_coeff_zero]
  simp [divDiffBlock, matPowerSum, divDiffCoeff, ratTaylorCoeff_one_zero,
    size_quartic, hx, hy]
  norm_num

/-- Degenerate case: at the saddle `y = Y₁ = 0` the divided difference `(V₂'(y) - V₂'(M₂))/(y - M₂)`
is regular and equals `V₂'' = 2`, so the `T¹` coefficient of `E(1, 0)` is still `-1 · 2 + 1 = -1`
(kills the junk value `0` of a divided difference that divides by `(y - Y₁)^(k+1)` at `y = Y₁`). -/
theorem loopPolynomial_gauss_coeff_one_saddle :
    PowerSeries.coeff 1 ((quartic 0).loopPolynomial 1 0) = -1 := by
  rw [loopPolynomial_quartic, map_add, PowerSeries.coeff_X, if_pos rfl,
    TwoMatrixModel.expectation, partitionFunction_gauss, inv_one, mul_one, map_sub,
    PowerSeries.coeff_C, if_neg one_ne_zero, zero_sub, mul_assoc, PowerSeries.coeff_succ_X_mul 0,
    PowerSeries.coeff_C_mul, formalIntegral_gauss_coeff_zero]
  simp [divDiffBlock, matPowerSum, divDiffCoeff, ratTaylorCoeff_one_zero,
    size_quartic]
  norm_num

theorem resolventY_gauss_coeff_zero (x : ℂ) :
    PowerSeries.coeff 0 ((quartic 0).resolventY x) = x := by
  rw [TwoMatrixModel.resolventY, map_sub, PowerSeries.coeff_C, if_pos rfl, mul_assoc,
    PowerSeries.coeff_zero_X_mul, sub_zero]
  simp

theorem resolventY_gauss_coeff_one (x : ℂ) :
    PowerSeries.coeff 1 ((quartic 0).resolventY x) = -1 / x := by
  rw [TwoMatrixModel.resolventY, TwoMatrixModel.expectation, partitionFunction_gauss, inv_one,
    mul_one, map_sub, PowerSeries.coeff_C, if_neg one_ne_zero, zero_sub, mul_assoc,
    PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_C_mul, formalIntegral_gauss_coeff_zero]
  simp [TwoMatrixModel.resolventBlock, matPowerSum, size_quartic]
  ring

theorem resolventU_gauss_coeff_zero (x y : ℂ) :
    PowerSeries.coeff 0 ((quartic 0).resolventU x y) = x - 2 * y := by
  rw [resolventU_quartic, map_add, PowerSeries.coeff_C, if_pos rfl, mul_assoc,
    PowerSeries.coeff_zero_X_mul, add_zero]
  simp

/-- The loop equation (10-24) `(y - y(x)) U(x, y) + (T²/n²) U(x, y; x) = E(x, y)` at
order `T¹` in the Gaussian model, where both sides are `-1` for `x, y ≠ 0` (kills the constant
`c/T` and the constant `-T` in `E`). -/
theorem loopEquation_gauss_coeff_one (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    PowerSeries.coeff 1
        ((PowerSeries.C y - (quartic 0).resolventY x) * (quartic 0).resolventU x y +
          PowerSeries.X ^ 2 * PowerSeries.C (((quartic 0).size : ℂ) ^ 2)⁻¹ *
            (quartic 0).resolventUTwo x y x) =
      PowerSeries.coeff 1 ((quartic 0).loopPolynomial x y) := by
  rw [loopPolynomial_gauss_coeff_one x y hx hy, map_add, mul_assoc (PowerSeries.X ^ 2),
    PowerSeries.coeff_X_pow_mul', if_neg (by norm_num), add_zero, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [map_sub, PowerSeries.coeff_C, ↓reduceIte, one_ne_zero, zero_add]
  rw [resolventY_gauss_coeff_zero, resolventY_gauss_coeff_one, resolventU_gauss_coeff_zero,
    resolventU_gauss_coeff_one x y hx hy]
  field_simp
  ring

theorem laplacian_X {σ : Type*} [Fintype σ] [DecidableEq σ] (G : σ → σ → ℂ) (u : σ) :
    laplacian G (MvPolynomial.X u) = 0 := by
  simpa using laplacian_X_pow G u 1

theorem divDiffCoeff_X (x : ℂ) (hx : x ≠ 0) (k : ℕ) (hk : 1 ≤ k) :
    divDiffCoeff Polynomial.X 1 0 x k = 0 := by
  rw [divDiffCoeff, if_neg hx]
  simp [ratTaylorCoeff_one_zero, Polynomial.coeff_X, Finset.sum_ite_eq, Finset.mem_range,
    show 1 < k + 1 by omega]

theorem resolventU_gauss_coeff_two (x y : ℂ) (hy : y ≠ 0) :
    PowerSeries.coeff 2 ((quartic 0).resolventU x y) = 4 / x ^ 3 := by
  rw [resolventU_quartic, TwoMatrixModel.expectation, partitionFunction_gauss, inv_one,
    mul_one, map_add, PowerSeries.coeff_C, if_neg two_ne_zero, zero_add, mul_assoc,
    PowerSeries.coeff_succ_X_mul 1, PowerSeries.coeff_C_mul, formalIntegral_gauss_coeff_one]
  dsimp only
  rw [Fin.sum_univ_one, Matrix.trace_fin_one, Matrix.mul_apply, Fin.sum_univ_one,
    TwoMatrixModel.resolventBlock, divDiffBlock, matPowerSum, matPowerSum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, fin_one_pow_apply, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, TwoMatrixModel.entryMatrix, Matrix.of_apply, if_true,
    divDiffCoeff, if_neg hy, ratTaylorCoeff_one_zero]
  simp [Polynomial.coeff_X, wickMoment, laplacian_X_pow, propagator_quartic_self, size_quartic, hy,
    laplacian_X, laplacian_one]
  field_simp
  ring

/-- In the Gaussian model the `T¹` coefficient of the connected `U(x, y; x')` is
`4/(x² x'²)` for `x, x' ≠ 0`, `y ≠ 0` (`⟨A²⟩ = 2`, `(V₂'(y) - V₂'(0))/(y - 0) = 2`; kills the
second resolvent taken at `x` instead of `x'`). -/
theorem resolventUTwo_gauss_coeff_one (x y x' : ℂ) (hx : x ≠ 0) (hx' : x' ≠ 0) (hy : y ≠ 0) :
    PowerSeries.coeff 1 ((quartic 0).resolventUTwo x y x') = 4 / (x ^ 2 * x' ^ 2) := by
  have hPQ : wickMoment (quartic 0).propagator 1
      ((∑ i, ((quartic 0).resolventBlock x i 2 * divDiffBlock (quartic 0) true y i 2).trace) *
        ∑ i, ((quartic 0).resolventBlock x' i 2).trace) =
      4 / (x ^ 3 * x') + 4 / (x ^ 2 * x' ^ 2) + 4 / (x * x' ^ 3) := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one, Matrix.trace_fin_one, Matrix.trace_fin_one,
      Matrix.mul_apply, Fin.sum_univ_one, TwoMatrixModel.resolventBlock,
      TwoMatrixModel.resolventBlock, divDiffBlock]
    simp only [matPowerSum, Matrix.sum_apply, Matrix.smul_apply, fin_one_pow_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, TwoMatrixModel.entryMatrix,
      Matrix.of_apply, if_true, divDiffCoeff, if_neg hy, ratTaylorCoeff_one_zero]
    simp [Polynomial.coeff_X, wickMoment, laplacian_apply, hy]
    simp only [Fintype.sum_sigma, Fintype.sum_prod_type, Fin.sum_univ_one, Fintype.sum_bool]
    simp [propagator_quartic_self, map_ofNat]
    field_simp
    ring
  have hP0 : PowerSeries.coeff 0 ((quartic 0).formalIntegral fun K =>
      ∑ i, ((quartic 0).resolventBlock x i K * divDiffBlock (quartic 0) true y i K).trace) =
      2 / x := by
    rw [formalIntegral_gauss_coeff_zero]
    simp [TwoMatrixModel.resolventBlock, divDiffBlock, matPowerSum, divDiffCoeff,
      ratTaylorCoeff_one_zero, hy]
    ring
  have hQ0 : PowerSeries.coeff 0 ((quartic 0).formalIntegral fun K =>
      ∑ i, ((quartic 0).resolventBlock x' i K).trace) = 1 / x' := by
    rw [formalIntegral_gauss_coeff_zero]
    simp [TwoMatrixModel.resolventBlock, matPowerSum]
  have hP1 : PowerSeries.coeff 1 ((quartic 0).formalIntegral fun K =>
      ∑ i, ((quartic 0).resolventBlock x i K * divDiffBlock (quartic 0) true y i K).trace) =
      4 / x ^ 3 := by
    have h := resolventU_gauss_coeff_two x y hy
    rwa [resolventU_quartic, TwoMatrixModel.expectation, partitionFunction_gauss, inv_one,
      mul_one, map_add, PowerSeries.coeff_C, if_neg two_ne_zero, zero_add, mul_assoc,
      PowerSeries.coeff_succ_X_mul 1, PowerSeries.coeff_C_mul, size_quartic, Nat.cast_one,
      inv_one, one_mul] at h
  have hQ1 : PowerSeries.coeff 1 ((quartic 0).formalIntegral fun K =>
      ∑ i, ((quartic 0).resolventBlock x' i K).trace) = 2 / x' ^ 3 := by
    rw [formalIntegral_gauss_coeff_one, wick_resolvent_gauss]
  rw [resolventUTwo_quartic, TwoMatrixModel.expectation, TwoMatrixModel.expectation,
    TwoMatrixModel.expectation, partitionFunction_gauss, inv_one, mul_one, mul_one, mul_one,
    map_sub, formalIntegral_gauss_coeff_one, hPQ, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  dsimp only
  rw [hP0, hQ0, hP1, hQ1]
  field_simp
  ring

theorem loopPolynomial_gauss_coeff_two (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    PowerSeries.coeff 2 ((quartic 0).loopPolynomial x y) = 0 := by
  rw [loopPolynomial_quartic, map_add, PowerSeries.coeff_X, if_neg (by norm_num),
    TwoMatrixModel.expectation, partitionFunction_gauss, inv_one, mul_one, map_sub,
    PowerSeries.coeff_C, if_neg two_ne_zero, zero_sub, mul_assoc, PowerSeries.coeff_succ_X_mul 1,
    PowerSeries.coeff_C_mul, formalIntegral_gauss_coeff_one]
  dsimp only
  rw [Fin.sum_univ_one, Matrix.trace_fin_one, Matrix.mul_apply, Fin.sum_univ_one,
    divDiffBlock, divDiffBlock, matPowerSum, matPowerSum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, fin_one_pow_apply, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add, TwoMatrixModel.entryMatrix, Matrix.of_apply, if_true,
    divDiffCoeff, if_neg hy, ratTaylorCoeff_one_zero]
  simp [Polynomial.coeff_X, wickMoment, size_quartic, hy, laplacian_apply,
    divDiffCoeff_X x hx 1 le_rfl, divDiffCoeff_X x hx 2 (by norm_num)]

/-- The loop equation (10-24) `(y - y(x)) U(x, y) + (T²/n²) U(x, y; x) = E(x, y)` at
order `T²` in the Gaussian model, where both sides are `0` for `x, y ≠ 0` (kills the plain,
unconnected `U(x, y; x)`, with which the left side is `2/x²`). -/
theorem loopEquation_gauss_coeff_two (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
    PowerSeries.coeff 2
        ((PowerSeries.C y - (quartic 0).resolventY x) * (quartic 0).resolventU x y +
          PowerSeries.X ^ 2 * PowerSeries.C (((quartic 0).size : ℂ) ^ 2)⁻¹ *
            (quartic 0).resolventUTwo x y x) =
      PowerSeries.coeff 2 ((quartic 0).loopPolynomial x y) := by
  rw [loopPolynomial_gauss_coeff_two x y hx hy, map_add, mul_assoc (PowerSeries.X ^ 2),
    PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self, PowerSeries.coeff_C_mul,
    resolventUTwo_gauss_coeff_zero x y x, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [map_sub, PowerSeries.coeff_C, ↓reduceIte, one_ne_zero, zero_add, Nat.succ_ne_zero]
  rw [resolventY_gauss_coeff_zero, resolventY_gauss_coeff_one, resolventY_gauss_coeff_two x hx,
    resolventU_gauss_coeff_zero, resolventU_gauss_coeff_one x y hx hy,
    resolventU_gauss_coeff_two x y hy]
  field_simp
  ring

/-- `Z_2MM(0)` is the constant term of the Vandermonde factor. -/
theorem partitionFunction_coeff_zero (m : TwoMatrixModel) :
    PowerSeries.coeff 0 m.partitionFunction = MvPolynomial.constantCoeff m.vandermonde := by
  simp [TwoMatrixModel.partitionFunction, TwoMatrixModel.formalIntegral,
    TwoMatrixModel.integralCoeff, wickMoment]

theorem ratTaylorCoeff_one_one (p : Polynomial ℂ) (x₀ : ℂ) :
    ratTaylorCoeff p 1 x₀ 1 = p.derivative.eval x₀ := by
  simp [ratTaylorCoeff, Polynomial.coeff_coe, Polynomial.taylor_coeff_one]

/-- A model with two saddle points: `V₁'(x) = x²`, `V₂'(y) = y/2`, saddles `(0, 0)` and `(2, 4)`,
fillings `(1, 1)`. `V₁''V₂''` is `0` at `(0, 0)` and `2` at `(2, 4)`. -/
abbrev twoSaddle : TwoMatrixModel where
  numer₁ := Polynomial.X ^ 2
  denom₁ := 1
  numer₂ := Polynomial.C (1 / 2) * Polynomial.X
  denom₂ := 1
  coprime₁ := isCoprime_one_right
  coprime₂ := isCoprime_one_right
  d := 2
  saddleX := ![0, 2]
  saddleY := ![0, 4]
  saddle_injective := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff]
  denom₁_ne := fun _ => by simp
  denom₂_ne := fun _ => by simp
  saddle₁ := fun i => by fin_cases i <;> norm_num
  saddle₂ := fun i => by fin_cases i <;> norm_num
  nondegenerate := fun i => by
    rw [ratTaylorCoeff_one_one, ratTaylorCoeff_one_one]
    fin_cases i <;> norm_num [Polynomial.derivative_X_pow]
  filling := fun _ => 1

theorem vandermonde_twoSaddle_constantCoeff :
    MvPolynomial.constantCoeff twoSaddle.vandermonde = 8 := by
  simp only [TwoMatrixModel.vandermonde, Fin.prod_univ_two, TwoMatrixModel.entryMatrix]
  simp only [lt_self_iff_false, if_false, zero_lt_one, if_true, not_lt_zero, one_mul, mul_one]
  let : Unique (Fin 1 × Fin 1) := { default := (0, 0), uniq := fun _ => Subsingleton.elim _ _ }
  rw [Matrix.det_unique, Matrix.det_unique]
  simp [Matrix.kroneckerMap_apply]
  norm_num

/-- Characterisation `Z_2MM(0) = Π_{i>j} (X_i - X_j)^{n_i n_j} (Y_i - Y_j)^{n_i n_j}` at the
two-saddle model: `(2 - 0)(4 - 0) = 8` (kills a Vandermonde over all `j ≠ i`, which gives `64`). -/
theorem partitionFunction_twoSaddle_coeff_zero :
    PowerSeries.coeff 0 twoSaddle.partitionFunction = 8 := by
  rw [partitionFunction_coeff_zero, vandermonde_twoSaddle_constantCoeff]

theorem formalIntegral_coeff_zero (m : TwoMatrixModel) (obs : ℕ → MvPolynomial m.Var ℂ) :
    PowerSeries.coeff 0 (m.formalIntegral obs) =
      MvPolynomial.constantCoeff m.vandermonde * MvPolynomial.constantCoeff (obs 0) := by
  simp [TwoMatrixModel.formalIntegral, TwoMatrixModel.integralCoeff, wickMoment]

/-- The constant term of an expectation is that of the observable. -/
theorem expectation_coeff_zero (m : TwoMatrixModel)
    (hm : MvPolynomial.constantCoeff m.vandermonde ≠ 0) (obs : ℕ → MvPolynomial m.Var ℂ) :
    PowerSeries.coeff 0 (m.expectation obs) = MvPolynomial.constantCoeff (obs 0) := by
  have h0 := partitionFunction_coeff_zero m
  have h1 := formalIntegral_coeff_zero m obs
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h0 h1 ⊢
  rw [TwoMatrixModel.expectation, map_mul, PowerSeries.constantCoeff_inv, h0, h1,
    mul_right_comm, mul_inv_cancel₀ hm, one_mul]

/-- The first divided difference is `(f(z₀) - f(z₁))/(z₀ - z₁)`. -/
theorem dividedDifference_pair {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (h : ∀ l, l = i ∨ l = j) (z : ι → ℂ) (f : ι → ℕ → ℂ) {k : ι → ℕ} (hk : k = 0) :
    dividedDifference z f k = (f i 0 - f j 0) / (z i - z j) := by
  have hu : (univ : Finset ι) = {i, j} := by ext l; simp [h l]
  have hi : ({i, j} : Finset ι).erase i = {j} := by simp [hij]
  have hj : ({i, j} : Finset ι).erase j = {i} := by ext l; simp; grind
  rw [dividedDifference, hu, sum_pair hij, hi, hj, hk]
  simp
  rw [← neg_sub (z i), inv_neg]
  ring

/-- `M₁` and `M₂` are not block diagonal in the same basis. For the spectral projections `P`
of `M₁` near `X₁ = 0` and `Q` of `M₂` near `Y₂ = 4` in the two-saddle model, the expectation of
`Tr P Q` is `T n₁ n₂ / (n (X₁ - X₂)(Y₁ - Y₂)) + O(T²)`, with first coefficient `1/16`. This is the
size of the off-diagonal entries of the unitary matrix between the two bases (kills the trace taken
block by block, which gives `0`). -/
theorem mixedExpectation_twoSaddle_coeff_one :
    PowerSeries.coeff 1 (mixedExpectation twoSaddle (fun i k => if i = 0 ∧ k = 0 then 1 else 0)
      (fun i k => if i = 1 ∧ k = 0 then 1 else 0) fun _ => 1) = 1 / 16 := by
  have hS : (univ.filter fun S : Finset (Fin 2) => S.Nonempty) = {{0}, {1}, univ} := by decide
  have h0 (f g) (i : Fin 2) (h : ∀ K, matPowerSum (f i) K (twoSaddle.entryMatrix false i) *
      matPowerSum (g i) K (twoSaddle.entryMatrix true i) = 0) :
      twoSaddle.expectation (fun K => mixedTrace twoSaddle f g {i} K * 1) = 0 := by
    have hz : (fun K => mixedTrace twoSaddle f g {i} K * 1) = fun _ => 0 := funext fun K => by
      rw [mixedTrace_singleton, h, Matrix.trace_zero, zero_mul]
    rw [hz]
    ext k
    simp [TwoMatrixModel.expectation, TwoMatrixModel.formalIntegral, TwoMatrixModel.integralCoeff,
      wickMoment_zero, PowerSeries.coeff_mul]
  rw [mixedExpectation, hS, sum_insert (by decide), sum_insert (by decide),
    sum_singleton, h0 _ _ 0 fun K => by simp [matPowerSum], h0 _ _ 1 fun K => by simp [matPowerSum]]
  rw [mul_zero, mul_zero, zero_add, zero_add, show #(univ : Finset (Fin 2)) - 1 = 1 from rfl,
    pow_one, neg_mul, map_neg, mul_assoc, PowerSeries.coeff_succ_X_mul 0, PowerSeries.coeff_C_mul,
    expectation_coeff_zero _ (by rw [vandermonde_twoSaddle_constantCoeff]; norm_num)]
  have hd (z : Fin 2 → ℂ) (f : Fin 2 → ℕ → ℂ) (k : ↥(univ : Finset (Fin 2)) → ℕ) (hk : k = 0) :
      dividedDifference (fun i : (univ : Finset (Fin 2)) => z i) (fun i => f i) k =
        (f 0 0 - f 1 0) / (z 0 - z 1) :=
    dividedDifference_pair (i := ⟨0, mem_univ 0⟩) (j := ⟨1, mem_univ 1⟩) (by simp)
      (fun ⟨l, _⟩ => by fin_cases l <;> simp) _ _ hk
  have hf := hd ![0, 2] (fun i k => if i = 0 ∧ k = 0 then 1 else 0) (fun _ => 0) rfl
  have hg := hd ![0, 4] (fun i k => if i = 1 ∧ k = 0 then 1 else 0) (fun _ => 0) rfl
  have hn : twoSaddle.size = 2 := rfl
  rw [mixedTrace, hn]
  simp [hf, hg]
  norm_num

/-- `M_{(1,1)}(z₀, z₁) = 2 z₀ z₁` (ordered distinct indices: twice Mathlib's `msymm`,
and not `(z₀ + z₁)²`). -/
theorem augmentedMsymm_one_one :
    MvPolynomial.augmentedMsymm (Fin 2) ℂ ![1, 1] =
      2 * MvPolynomial.X 0 * MvPolynomial.X 1 := by
  have h : (Finset.univ.filter fun f : Fin 2 → Fin 2 => Function.Injective f) =
      {![0, 1], ![1, 0]} := by decide
  rw [MvPolynomial.augmentedMsymm, h, Finset.sum_pair (by decide)]
  simp [Fin.prod_univ_two]
  ring

/-- Degenerate case: more parts than variables gives `M_λ = 0`. -/
theorem augmentedMsymm_one_one_fin_one :
    MvPolynomial.augmentedMsymm (Fin 1) ℂ ![1, 1] = 0 := by
  have h : (Finset.univ.filter fun f : Fin 2 → Fin 1 => Function.Injective f) = ∅ := by decide
  rw [MvPolynomial.augmentedMsymm, h, Finset.sum_empty]

/-- Agreement: for one part `M_{(a)} = Σ_i z_i^a`, Mathlib's power sum `psum`. -/
theorem augmentedMsymm_single (σ : Type*) [Fintype σ] [DecidableEq σ] (a : ℕ) :
    MvPolynomial.augmentedMsymm σ ℂ ![a] = MvPolynomial.psum σ ℂ a := by
  rw [MvPolynomial.augmentedMsymm, Finset.filter_true_of_mem fun f _ =>
    Function.injective_of_subsingleton f, MvPolynomial.psum]
  exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) σ) _ _ fun f => by simp

/-- `n_1((2,1,1)) = 2` and `n_3((2,1,1)) = 0`. -/
theorem partMultiplicity_two_one_one :
    MvPolynomial.partMultiplicity ![2, 1, 1] 1 = 2 ∧
      MvPolynomial.partMultiplicity ![2, 1, 1] 3 = 0 := by
  decide

/-- The quartic–quadratic two-matrix model at size `n = 2`: `V₁'(x) = x + x³`, `V₂'(y) = 2y`, the
saddle point `(0, 0)`, filling `n₁ = 2` (`M₁`, `M̃₁` are `2 × 2`). -/
abbrev quarticTwo : TwoMatrixModel where
  numer₁ := Polynomial.X + Polynomial.X ^ 3
  denom₁ := 1
  numer₂ := Polynomial.C 2 * Polynomial.X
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
    rw [ratTaylorCoeff_one_zero, ratTaylorCoeff_one_zero]
    norm_num [Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]
  filling := fun _ => 2

theorem size_quarticTwo : quarticTwo.size = 2 := by simp [TwoMatrixModel.size]

theorem vandermonde_quarticTwo : quarticTwo.vandermonde = 1 := by
  simp [TwoMatrixModel.vandermonde]

/-- Normalisation `⟨1⟩ = 1` of the Gaussian integral (10-19): `Z_2MM(0) = 1` at `quarticTwo`. -/
theorem partitionFunction_quarticTwo_coeff_zero :
    PowerSeries.coeff 0 quarticTwo.partitionFunction = 1 := by
  rw [partitionFunction_coeff_zero, vandermonde_quarticTwo, map_one]

/-- The variable `A₁₁ = (M₁ - X₁)₁₁` of `quarticTwo`. -/
abbrev w₀ : quarticTwo.Var := ⟨0, false, 0, 0⟩

/-- The propagator of (10-19) at `T = 1`: `⟨A₁₁ A₁₁⟩ = V₂''/(n (V₁''V₂'' - 1)) = 2/(2 · 1) = 1`. -/
theorem propagator_quarticTwo_w₀ : quarticTwo.propagator w₀ w₀ = 1 := by
  norm_num [TwoMatrixModel.propagator, TwoMatrixModel.hess, size_quarticTwo,
    ratTaylorCoeff_one_zero, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X]

end RandomMatrix.TwoMatrixModel.Sanity

end

namespace RandomMatrix.TwoMatrixModel.Sanity

/-- The bijections `A ≃ B` that carry a colouring `c` of `A` to a colouring `d` of `B` are the
families of bijections between the colour classes. -/
def fiberwiseEquiv {A B ι : Type*} (c : A → ι) (d : B → ι) :
    {e : A ≃ B // ∀ a, d (e a) = c a} ≃ (∀ i : ι, {a // c a = i} ≃ {b // d b = i}) where
  toFun e i := Equiv.subtypeEquiv e.1 (fun a => by rw [e.2 a])
  invFun g := ⟨(Equiv.sigmaFiberEquiv c).symm.trans
    ((Equiv.sigmaCongrRight g).trans (Equiv.sigmaFiberEquiv d)), fun a => (g (c a) ⟨a, rfl⟩).2⟩
  left_inv e := Subtype.ext (Equiv.ext fun a => rfl)
  right_inv g := by
    funext i
    ext ⟨a, ha⟩
    subst ha
    rfl

/-- Two colourings with the same multiset of colours are matched by `Π_i n_i!` bijections, where
`n_i` is the number of points of colour `i`. -/
lemma card_equiv_of_map_eq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (c : A → ℕ) (d : B → ℕ) (N : ℕ) (hc : ∀ a, c a < N)
    (h : Multiset.map c Finset.univ.val = Multiset.map d Finset.univ.val) :
    Nat.card {e : A ≃ B // ∀ a, d (e a) = c a} =
      ∏ i ∈ Finset.range N, (Finset.univ.filter (c · = i)).card.factorial := by
  have hd : ∀ b, d b < N := fun b => by
    have hb : d b ∈ Multiset.map c Finset.univ.val := by
      rw [h]; exact Multiset.mem_map_of_mem d (Finset.mem_univ_val b)
    obtain ⟨a, -, ha⟩ := Multiset.mem_map.mp hb
    exact ha ▸ hc a
  have hcard : ∀ i : ℕ, Fintype.card {a // c a = i} = Fintype.card {b // d b = i} := fun i => by
    have hA : Fintype.card {a // c a = i} = Multiset.count i (Multiset.map c Finset.univ.val) := by
      rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
      simp only [eq_comm]
    have hB : Fintype.card {b // d b = i} = Multiset.count i (Multiset.map d Finset.univ.val) := by
      rw [Multiset.count_map, Fintype.card_subtype, Finset.card_def, Finset.filter_val]
      simp only [eq_comm]
    rw [hA, hB, h]
  let c' : A → Fin N := fun a => ⟨c a, hc a⟩
  let d' : B → Fin N := fun b => ⟨d b, hd b⟩
  have e1 : {e : A ≃ B // ∀ a, d (e a) = c a} ≃ {e : A ≃ B // ∀ a, d' (e a) = c' a} :=
    Equiv.subtypeEquivRight fun e => forall_congr' fun a => by simp [c', d', Fin.ext_iff]
  have hfib : ∀ i : Fin N, Fintype.card {a // c' a = i} = (Finset.univ.filter (c · = i.1)).card :=
    fun i => by
      rw [Fintype.card_subtype]
      simp [c', Fin.ext_iff]
  have hfib' : ∀ i : Fin N, Fintype.card {b // d' b = i} = Fintype.card {a // c' a = i} :=
    fun i => by
      rw [hfib, ← Fintype.card_subtype, hcard, Fintype.card_subtype, Fintype.card_subtype]
      simp [d', Fin.ext_iff]
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (e1.trans (fiberwiseEquiv c' d')),
    Fintype.card_pi,
    ← Fin.prod_univ_eq_prod_range (fun i => (Finset.univ.filter (c · = i)).card.factorial) N]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_equiv (Fintype.equivOfCardEq (hfib' i).symm), hfib]

/-- The multiset in which each `f j` occurs `l j` times. -/
def weightedMultiset {σ : Type*} {ℓ : ℕ} (l : Fin ℓ → ℕ) (f : Fin ℓ → σ) : Multiset σ :=
  ∑ j, l j • ({f j} : Multiset σ)

lemma card_weightedMultiset {σ : Type*} {ℓ : ℕ} (l : Fin ℓ → ℕ) (f : Fin ℓ → σ) :
    Multiset.card (weightedMultiset l f) = ∑ j, l j := by
  simp [weightedMultiset, Multiset.card_sum]

lemma prod_map_weightedMultiset {σ M : Type*} [CommMonoid M] {ℓ : ℕ} (l : Fin ℓ → ℕ)
    (f : Fin ℓ → σ) (g : σ → M) :
    ((weightedMultiset l f).map g).prod = ∏ j, g (f j) ^ l j := by
  have h : (weightedMultiset l f).map g = ∑ j, l j • ({g (f j)} : Multiset M) := by
    rw [weightedMultiset, ← Multiset.mapAddMonoidHom_apply, map_sum]
    simp [Multiset.map_nsmul]
  rw [h, Multiset.prod_sum]
  simp [Multiset.prod_nsmul]

lemma mem_weightedMultiset {σ : Type*} {ℓ : ℕ} (l : Fin ℓ → ℕ) (hl : ∀ j, 0 < l j)
    (f : Fin ℓ → σ) (x : σ) : x ∈ weightedMultiset l f ↔ ∃ j, f j = x := by
  rw [weightedMultiset, Multiset.mem_sum]
  constructor
  · rintro ⟨j, -, hj⟩
    exact ⟨j, (Multiset.mem_singleton.mp (Multiset.mem_nsmul.mp hj).2).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨j, Finset.mem_univ j,
      Multiset.mem_nsmul.mpr ⟨(hl j).ne', Multiset.mem_singleton_self _⟩⟩

lemma count_weightedMultiset {σ : Type*} [DecidableEq σ] {ℓ : ℕ} (l : Fin ℓ → ℕ)
    (f : Fin ℓ → σ) (hf : Function.Injective f) (j : Fin ℓ) :
    Multiset.count (f j) (weightedMultiset l f) = l j := by
  rw [weightedMultiset, Multiset.count_sum', Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hf.ne hk.symm]
  · intro h
    exact absurd (Finset.mem_univ j) h

lemma dedup_map_count_weightedMultiset {σ : Type*} [DecidableEq σ] {ℓ : ℕ} (l : Fin ℓ → ℕ)
    (hl : ∀ j, 0 < l j) (f : Fin ℓ → σ) (hf : Function.Injective f) :
    (weightedMultiset l f).dedup.map (weightedMultiset l f).count = Finset.univ.val.map l := by
  have hd : (weightedMultiset l f).dedup = Finset.univ.val.map f := by
    rw [Multiset.Nodup.ext (Multiset.nodup_dedup _) (Multiset.Nodup.map hf Finset.univ.nodup)]
    intro x
    rw [Multiset.mem_dedup, mem_weightedMultiset l hl, Multiset.mem_map]
    simp
  rw [hd, Multiset.map_map]
  exact Multiset.map_congr rfl fun j _ => count_weightedMultiset l f hf j

lemma weightedMultiset_val_comp {σ : Type*} [DecidableEq σ] {ℓ : ℕ} (l : Fin ℓ → ℕ)
    (hl : ∀ j, 0 < l j) (s : Multiset σ) (e : Fin ℓ ≃ {x // x ∈ s.toFinset})
    (he : ∀ j, Multiset.count (e j).1 s = l j) :
    weightedMultiset l (fun j => (e j).1) = s := by
  have hinj : Function.Injective (fun j => (e j).1) := Subtype.val_injective.comp e.injective
  ext x
  by_cases hx : x ∈ s
  · obtain ⟨j, hj⟩ := e.surjective ⟨x, Multiset.mem_toFinset.mpr hx⟩
    have hxj : (fun j => (e j).1) j = x := congrArg Subtype.val hj
    rw [← hxj, count_weightedMultiset l _ hinj j, he j]
  · rw [Multiset.count_eq_zero_of_notMem hx, Multiset.count_eq_zero,
      mem_weightedMultiset l hl]
    rintro ⟨j, rfl⟩
    exact hx (Multiset.mem_toFinset.mp (e j).2)

lemma mem_toFinset_of_weightedMultiset_eq {σ : Type*} [DecidableEq σ] {ℓ : ℕ} (l : Fin ℓ → ℕ)
    (hl : ∀ j, 0 < l j) {s : Multiset σ} {f : Fin ℓ → σ} (hs : weightedMultiset l f = s)
    (x : σ) : x ∈ s.toFinset ↔ ∃ j, f j = x := by
  rw [Multiset.mem_toFinset, ← hs, mem_weightedMultiset l hl]

/-- The injective `f` with `weightedMultiset l f = s` are the bijections from `Fin ℓ` onto the
support of `s` under which `f j` has multiplicity `l j` in `s`. -/
noncomputable def fiberEquiv {σ : Type*} [DecidableEq σ] {ℓ : ℕ} (l : Fin ℓ → ℕ)
    (hl : ∀ j, 0 < l j) (s : Multiset σ) :
    {f : Fin ℓ → σ // Function.Injective f ∧ weightedMultiset l f = s} ≃
      {e : Fin ℓ ≃ {x // x ∈ s.toFinset} // ∀ j, Multiset.count (e j).1 s = l j} where
  toFun f := ⟨Equiv.ofBijective
      (fun j => ⟨f.1 j, (mem_toFinset_of_weightedMultiset_eq l hl f.2.2 _).mpr ⟨j, rfl⟩⟩)
      ⟨fun _ _ hjk => f.2.1 (congrArg Subtype.val hjk), fun b =>
        ((mem_toFinset_of_weightedMultiset_eq l hl f.2.2 b.1).mp b.2).imp
          fun _ hj => Subtype.ext hj⟩,
    fun j => (congrArg (Multiset.count (f.1 j)) f.2.2).symm.trans
      (count_weightedMultiset l f.1 f.2.1 j)⟩
  invFun e := ⟨fun j => (e.1 j).1, Subtype.val_injective.comp e.1.injective,
    weightedMultiset_val_comp l hl s e.1 e.2⟩
  left_inv _ := Subtype.ext (funext fun _ => rfl)
  right_inv _ := Subtype.ext (Equiv.ext fun _ => Subtype.ext rfl)

/-- Wick's theorem for two variables: `⟨x_u x_v⟩ = (G_uv + G_vu)/2`. -/
lemma wickMoment_X_mul_X {σ : Type*} [Fintype σ] [DecidableEq σ] (G : σ → σ → ℂ) (u v : σ) :
    RandomMatrix.wickMoment G 1 (MvPolynomial.X u * MvPolynomial.X v) = (G u v + G v u) / 2 := by
  have hz : ∀ x x₁ w : σ,
      MvPolynomial.pderiv x (if w = x₁ then (1 : MvPolynomial σ ℂ) else 0) = 0 := by
    intro x x₁ w
    split_ifs <;> simp
  have h : RandomMatrix.laplacian G (MvPolynomial.X u * MvPolynomial.X v : MvPolynomial σ ℂ) =
      MvPolynomial.C (G u v) + MvPolynomial.C (G v u) := by
    simp only [RandomMatrix.laplacian, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Derivation.coeFn_coe, Derivation.leibniz, MvPolynomial.pderiv_X,
      Pi.single_apply, smul_eq_mul, map_add, hz, mul_zero, zero_add, smul_add,
      Finset.sum_add_distrib]
    simp [MvPolynomial.smul_eq_C_mul, mul_ite, Finset.sum_ite_eq]
  rw [RandomMatrix.wickMoment, pow_one (RandomMatrix.laplacian G), h]
  simp
  ring

/-- The propagator is symmetric. -/
lemma propagator_symm (m : RandomMatrix.TwoMatrixModel) (u v : m.Var) :
    m.propagator u v = m.propagator v u := by
  obtain ⟨i, s, a, b⟩ := u
  obtain ⟨j, t, c, d⟩ := v
  by_cases hij : i = j
  · subst hij
    have h1 : ((c : ℕ) = b ∧ (d : ℕ) = a) ↔ ((a : ℕ) = d ∧ (b : ℕ) = c) :=
      ⟨fun h => ⟨h.2.symm, h.1.symm⟩, fun h => ⟨h.2.symm, h.1.symm⟩⟩
    simp only [RandomMatrix.TwoMatrixModel.propagator, true_and, h1]
    by_cases hst : s = t
    · subst hst
      rfl
    · rw [if_neg hst, if_neg (Ne.symm hst)]
  · simp [RandomMatrix.TwoMatrixModel.propagator, hij, Ne.symm hij]

/-- The propagator solves the Schwinger–Dyson equations of the quadratic action: it is the inverse
of `n [[V₁'', -1], [-1, V₂'']]` with the index structure `δ_ad δ_bc` inside one block. -/
lemma propagator_schwinger_dyson (m : RandomMatrix.TwoMatrixModel) (i : Fin m.d) (s : Bool)
    (a b : Fin (m.filling i)) (v : m.Var) :
    (m.size : ℂ) * (m.hess s i * m.propagator ⟨i, s, a, b⟩ v - m.propagator ⟨i, !s, a, b⟩ v) =
      if v = ⟨i, s, b, a⟩ then 1 else 0 := by
  have hsize : (m.size : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (lt_of_lt_of_le a.pos (Finset.single_le_sum (f := m.filling)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))).ne'
  have hnd : m.hess false i * m.hess true i - 1 ≠ 0 :=
    sub_ne_zero.mpr (by simpa [RandomMatrix.TwoMatrixModel.hess] using m.nondegenerate i)
  obtain ⟨i', t, c, d⟩ := v
  by_cases hi : i = i'
  · subst hi
    by_cases hcd : c = b ∧ d = a
    · obtain ⟨rfl, rfl⟩ := hcd
      have key : ∀ s' t' : Bool, m.propagator ⟨i, s', d, c⟩ ⟨i, t', c, d⟩ =
          ((m.size : ℂ) * (m.hess false i * m.hess true i - 1))⁻¹ *
            (if s' = t' then m.hess (!s') i else 1) := fun s' t' => by
        simp [RandomMatrix.TwoMatrixModel.propagator]
      have hv : ((⟨i, t, c, d⟩ : m.Var) = ⟨i, s, c, d⟩) ↔ t = s := by simp
      obtain ⟨D, hD, hD1⟩ : ∃ D : ℂ,
          ((m.size : ℂ) * (m.hess false i * m.hess true i - 1))⁻¹ = D ∧
            (m.size : ℂ) * (m.hess false i * m.hess true i - 1) * D = 1 :=
        ⟨_, rfl, mul_inv_cancel₀ (mul_ne_zero hsize hnd)⟩
      rw [key, key, if_congr hv rfl rfl, hD]
      cases s <;> cases t <;>
        simp only [Bool.not_false, Bool.not_true, ↓reduceIte, reduceCtorEq]
      · linear_combination hD1
      · ring
      · ring
      · linear_combination hD1
    · have h1 : ¬ ((a : ℕ) = d ∧ (b : ℕ) = c) := fun h =>
        hcd ⟨(Fin.ext h.2).symm, (Fin.ext h.1).symm⟩
      have h2 : ¬ ((⟨i, t, c, d⟩ : m.Var) = ⟨i, s, b, a⟩) := by
        intro h
        simp only [Sigma.mk.injEq, heq_eq_eq, true_and, Prod.mk.injEq] at h
        exact hcd h.2
      simp [RandomMatrix.TwoMatrixModel.propagator, h1, h2]
  · have h2 : ¬ ((⟨i', t, c, d⟩ : m.Var) = ⟨i, s, b, a⟩) := fun h =>
      hi (congrArg Sigma.fst h).symm
    simp [RandomMatrix.TwoMatrixModel.propagator, hi, h2]

/-- `(y - x₀) c_0 = f(y) - t_0` for the coefficients `c_k` of the divided difference of `f = p/q`
and its Taylor coefficients `t_k` at `x₀`. -/
lemma divDiffCoeff_zero_rel (p q : Polynomial ℂ) (x₀ y : ℂ) :
    (y - x₀) * RandomMatrix.divDiffCoeff p q x₀ y 0 =
      p.eval y / q.eval y - RandomMatrix.ratTaylorCoeff p q x₀ 0 := by
  rw [RandomMatrix.divDiffCoeff]
  split_ifs with h
  · rw [h, sub_self, zero_mul, ratTaylorCoeff_zero, sub_self]
  · have hy : y - x₀ ≠ 0 := sub_ne_zero.mpr h
    rw [Finset.sum_range_one, pow_zero, mul_one, zero_add, pow_one, mul_div_cancel₀ _ hy]

/-- `(y - x₀) c_{k+1} = c_k - t_{k+1}`. -/
lemma divDiffCoeff_succ_rel (p q : Polynomial ℂ) (x₀ y : ℂ) (k : ℕ) :
    (y - x₀) * RandomMatrix.divDiffCoeff p q x₀ y (k + 1) =
      RandomMatrix.divDiffCoeff p q x₀ y k - RandomMatrix.ratTaylorCoeff p q x₀ (k + 1) := by
  rw [RandomMatrix.divDiffCoeff, RandomMatrix.divDiffCoeff]
  split_ifs with h
  · rw [h, sub_self, zero_mul, sub_self]
  · have hy : y - x₀ ≠ 0 := sub_ne_zero.mpr h
    rw [Finset.sum_range_succ _ (k + 1)]
    field_simp
    ring

lemma matPowerSum_succ {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra ℂ R]
    (w : ℕ → ℂ) (K : ℕ) (A : Matrix ι ι R) :
    RandomMatrix.matPowerSum w (K + 1) A =
      RandomMatrix.matPowerSum w K A + w (K + 1) • A ^ (K + 1) :=
  Finset.sum_range_succ _ _

/-- `(y - x₀ - B) Σ_{k ≤ K} c_k B^k = f(y) - Σ_{k ≤ K} t_k B^k - c_K B^{K+1}` for a square matrix
`B`. -/
lemma sub_mul_matPowerSum_divDiffCoeff {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    [Algebra ℂ R] (p q : Polynomial ℂ) (x₀ y : ℂ) (B : Matrix ι ι R) (K : ℕ) :
    ((y - x₀) • (1 : Matrix ι ι R) - B) *
        RandomMatrix.matPowerSum (RandomMatrix.divDiffCoeff p q x₀ y) K B =
      (p.eval y / q.eval y) • (1 : Matrix ι ι R) -
          RandomMatrix.matPowerSum (RandomMatrix.ratTaylorCoeff p q x₀) K B -
        RandomMatrix.divDiffCoeff p q x₀ y K • B ^ (K + 1) := by
  induction K with
  | zero =>
    simp only [RandomMatrix.matPowerSum, zero_add, Finset.sum_range_one, pow_zero, pow_one]
    rw [sub_mul, smul_mul_smul_comm, mul_one, mul_smul_comm, mul_one, divDiffCoeff_zero_rel,
      sub_smul]
  | succ K ih =>
    rw [matPowerSum_succ, mul_add, ih, matPowerSum_succ, sub_mul, smul_mul_smul_comm, one_mul,
      mul_smul_comm, ← pow_succ', divDiffCoeff_succ_rel, sub_smul]
    abel

/-- For two parts the augmented monomial symmetric polynomial is given by power sums,
`M_{(a,b)} + p_{a+b} = p_a p_b` in any number of variables, the diagonal `i₁ = i₂` being exactly
what the clause ⸢pairwise distinct⸣ removes from `p_a p_b`: tests `MvPolynomial.augmentedMsymm`
against Mathlib's `MvPolynomial.psum`. -/
theorem augmentedMsymm_pair_add_psum (σ R : Type*) [CommSemiring R] [Fintype σ] [DecidableEq σ]
    (a b : ℕ) :
    MvPolynomial.augmentedMsymm σ R ![a, b] + MvPolynomial.psum σ R (a + b) =
      MvPolynomial.psum σ R a * MvPolynomial.psum σ R b := by
  have h1 : MvPolynomial.augmentedMsymm σ R ![a, b] =
      ∑ p ∈ (Finset.univ : Finset (σ × σ)).filter (fun p => p.1 ≠ p.2),
        (MvPolynomial.X p.1 ^ a * MvPolynomial.X p.2 ^ b : MvPolynomial σ R) := by
    rw [MvPolynomial.augmentedMsymm]
    refine Finset.sum_nbij' (fun f => (f 0, f 1)) (fun p => ![p.1, p.2]) ?_ ?_ ?_ ?_ ?_
    · intro f hf
      have hf' : Function.Injective f := (Finset.mem_filter.mp hf).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h => by simpa using hf' h⟩
    · intro p hp
      have hp' : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩
      fin_cases i <;> fin_cases j <;> simp_all
    · intro f _
      ext j
      fin_cases j <;> rfl
    · intro p _
      rfl
    · intro f _
      simp [Fin.prod_univ_two]
  have h2 : MvPolynomial.psum σ R (a + b) =
      ∑ p ∈ (Finset.univ : Finset (σ × σ)).filter (fun p => ¬ p.1 ≠ p.2),
        (MvPolynomial.X p.1 ^ a * MvPolynomial.X p.2 ^ b : MvPolynomial σ R) := by
    rw [MvPolynomial.psum]
    refine Finset.sum_nbij' (fun i => (i, i)) (fun p => p.1) ?_ ?_ ?_ ?_ ?_
    · intro i _
      simp
    · intro p _
      exact Finset.mem_univ _
    · intro i _
      rfl
    · intro p hp
      have hp' : p.1 = p.2 := not_not.mp (Finset.mem_filter.mp hp).2
      exact Prod.ext rfl hp'
    · intro i _
      exact pow_add _ _ _
  rw [h1, h2, Finset.sum_filter_add_sum_filter_not, MvPolynomial.psum, MvPolynomial.psum,
    Finset.sum_mul_sum, ← Finset.sum_product']
  rfl

/-- The multiplicities of a partition count every part once, `Σ_i n_i(λ) = ℓ(λ)`, and weigh it by
its size, `Σ_i i n_i(λ) = |λ|`, the sums running over all `i ≤ N` for any bound `N` on the parts:
tests `MvPolynomial.partMultiplicity`. Would fail for a `partMultiplicity` that counts the parts
`≥ i`. -/
theorem partMultiplicity_sum_rules {ℓ : ℕ} (l : Fin ℓ → ℕ) (N : ℕ) (hN : ∀ j, l j ≤ N) :
    ∑ i ∈ Finset.range (N + 1), MvPolynomial.partMultiplicity l i = ℓ ∧
      ∑ i ∈ Finset.range (N + 1), i * MvPolynomial.partMultiplicity l i = ∑ j, l j := by
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin ℓ)), l j ∈ Finset.range (N + 1) :=
    fun j _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (hN j))
  constructor
  · have h := Finset.card_eq_sum_card_fiberwise hmem
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  · rw [← Finset.sum_fiberwise_of_maps_to hmem l]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.partMultiplicity,
      Finset.sum_congr rfl (fun j hj => (Finset.mem_filter.mp hj).2), Finset.sum_const,
      smul_eq_mul, mul_comm]

/-- Agreement: the augmented monomial symmetric polynomial is Mathlib's monomial symmetric
polynomial times the symmetry factor of the partition, `M_λ = (Π_i n_i(λ)!) m_λ`, for every
partition `μ` whose parts are listed by `l`: tests `MvPolynomial.augmentedMsymm` and
`MvPolynomial.partMultiplicity` together, against `MvPolynomial.msymm`. Would fail for a
`partMultiplicity` that counts the parts `≥ i` (the factor would be `4` instead of `1` for
`λ = (2, 1)`). -/
theorem augmentedMsymm_eq_factorial_smul_msymm (σ R : Type*) [CommSemiring R] [Fintype σ]
    [DecidableEq σ] {n : ℕ} (μ : n.Partition) {ℓ : ℕ} (l : Fin ℓ → ℕ)
    (hl : Finset.univ.val.map l = μ.parts) :
    MvPolynomial.augmentedMsymm σ R l =
      (∏ i ∈ Finset.range (n + 1), (MvPolynomial.partMultiplicity l i).factorial) •
        MvPolynomial.msymm σ R μ := by
  have hpos : ∀ j, 0 < l j := fun j =>
    μ.parts_pos (hl ▸ Multiset.mem_map_of_mem l (Finset.mem_univ_val j))
  have hsum : ∑ j, l j = n := by
    rw [← μ.parts_sum, ← hl]
    rfl
  have hlt : ∀ j, l j < n + 1 := fun j =>
    Nat.lt_succ_of_le (hsum ▸ Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j))
  have hfiber : ∀ s : {a : Sym σ n // Nat.Partition.ofSym a = μ},
      ((Finset.univ.filter (fun f : Fin ℓ → σ => Function.Injective f)).filter
        (fun f => weightedMultiset l f = (s.1 : Multiset σ))).card =
      ∏ i ∈ Finset.range (n + 1), (MvPolynomial.partMultiplicity l i).factorial := by
    intro s
    have hparts : (s.1 : Multiset σ).dedup.map (fun x => Multiset.count x (s.1 : Multiset σ)) =
        μ.parts := congrArg Nat.Partition.parts s.2
    have hcol : Multiset.map l Finset.univ.val =
        Multiset.map (fun b : {x // x ∈ (s.1 : Multiset σ).toFinset} =>
          Multiset.count b.1 (s.1 : Multiset σ)) Finset.univ.val := by
      rw [hl, ← hparts, ← Multiset.toFinset_val]
      exact (Multiset.attach_map_val' _ _).symm
    rw [Finset.filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (fiberEquiv l hpos (s.1 : Multiset σ)),
      card_equiv_of_map_eq l _ (n + 1) hlt hcol]
    rfl
  have hmaps : ∀ f ∈ Finset.univ.filter (fun f : Fin ℓ → σ => Function.Injective f),
      weightedMultiset l f ∈ (Finset.univ.image
        (fun s : {a : Sym σ n // Nat.Partition.ofSym a = μ} => (s.1 : Multiset σ))) := by
    intro f hf
    have hf' : Function.Injective f := (Finset.mem_filter.mp hf).2
    exact Finset.mem_image.mpr ⟨⟨Sym.mk (weightedMultiset l f)
      (by rw [card_weightedMultiset, hsum]),
      Nat.Partition.ext ((dedup_map_count_weightedMultiset l hpos f hf').trans hl)⟩,
      Finset.mem_univ _, rfl⟩
  have hinj : Function.Injective
      (fun s : {a : Sym σ n // Nat.Partition.ofSym a = μ} => (s.1 : Multiset σ)) :=
    fun s t h => Subtype.ext (Sym.coe_injective h)
  have hmsymm : MvPolynomial.msymm σ R μ =
      ∑ s : {a : Sym σ n // Nat.Partition.ofSym a = μ},
        (Multiset.map MvPolynomial.X (s.1 : Multiset σ)).prod := rfl
  rw [MvPolynomial.augmentedMsymm, hmsymm, Finset.smul_sum,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_image (fun s _ t _ h => hinj h)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hfiber s, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun f hf => ?_
  rw [← (Finset.mem_filter.mp hf).2, prod_map_weightedMultiset]

/-- The Gaussian two-point functions of the matrix entries solve the Schwinger–Dyson equations of
the quadratic action `n Tr(V₁''/2 A² + V₂''/2 B² - A B)`, namely
`n (V_s'' ⟨(M_s)_ab (M_t)_cd⟩ - ⟨(M_!s)_ab (M_t)_cd⟩) = δ_st δ_ad δ_bc` inside one block and `0`
across blocks, where `⟨x y⟩` is the Wick moment of `x * y` for the propagator (10-19): tests
`RandomMatrix.TwoMatrixModel.hess`, `RandomMatrix.TwoMatrixModel.propagator` and
`RandomMatrix.TwoMatrixModel.entryMatrix` (with `RandomMatrix.wickMoment`). -/
theorem wickMoment_schwinger_dyson (m : RandomMatrix.TwoMatrixModel) (i j : Fin m.d) (s t : Bool)
    (a b : Fin (m.filling i)) (c d : Fin (m.filling j)) :
    (m.size : ℂ) *
        (m.hess s i * RandomMatrix.wickMoment m.propagator 1
            (m.entryMatrix s i a b * m.entryMatrix t j c d) -
          RandomMatrix.wickMoment m.propagator 1
            (m.entryMatrix (!s) i a b * m.entryMatrix t j c d)) =
      if (⟨j, t, c, d⟩ : m.Var) = ⟨i, s, b, a⟩ then 1 else 0 := by
  have h2 : ∀ u v : m.Var, RandomMatrix.wickMoment m.propagator 1
      (MvPolynomial.X u * MvPolynomial.X v) = m.propagator u v := fun u v => by
    rw [wickMoment_X_mul_X, propagator_symm m v u, add_self_div_two]
  rw [RandomMatrix.TwoMatrixModel.entryMatrix, RandomMatrix.TwoMatrixModel.entryMatrix,
    RandomMatrix.TwoMatrixModel.entryMatrix, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply,
    h2, h2]
  exact propagator_schwinger_dyson m i s a b ⟨j, t, c, d⟩

/-- In each block the truncated divided difference times `y - M` is `V'(y) - V'(M)` up to degree
`K`: `(y - M) Σ_{k ≤ K} c_k (M - M₀)^k = V'(y) - Σ_{k ≤ K} t_k (M - M₀)^k - c_K (M - M₀)^(K+1)`,
where `t_k` are the Taylor coefficients of `V'` at the saddle value `M₀`, for `M = M₁`, `V₁'`,
`M₀ = X_i` and for `M = M₂`, `V₂'`, `M₀ = Y_i`, for every `y` that is not a zero of the
denominator of `V'` (the value `y = M₀` included): tests
`divDiffBlock`. -/
theorem sub_mul_divDiffBlock (m : RandomMatrix.TwoMatrixModel) (y : ℂ) (i : Fin m.d) (K : ℕ) :
    (m.denom₁.eval y ≠ 0 →
      ((y - m.saddleX i) • 1 - m.entryMatrix false i) * divDiffBlock m false y i K =
        (m.numer₁.eval y / m.denom₁.eval y) • 1 -
          RandomMatrix.matPowerSum (RandomMatrix.ratTaylorCoeff m.numer₁ m.denom₁ (m.saddleX i)) K
            (m.entryMatrix false i) -
          RandomMatrix.divDiffCoeff m.numer₁ m.denom₁ (m.saddleX i) y K •
            m.entryMatrix false i ^ (K + 1)) ∧
      (m.denom₂.eval y ≠ 0 →
        ((y - m.saddleY i) • 1 - m.entryMatrix true i) * divDiffBlock m true y i K =
          (m.numer₂.eval y / m.denom₂.eval y) • 1 -
            RandomMatrix.matPowerSum (RandomMatrix.ratTaylorCoeff m.numer₂ m.denom₂ (m.saddleY i)) K
              (m.entryMatrix true i) -
            RandomMatrix.divDiffCoeff m.numer₂ m.denom₂ (m.saddleY i) y K •
              m.entryMatrix true i ^ (K + 1)) := by
  constructor
  · intro _
    rw [divDiffBlock, if_neg Bool.false_ne_true,
      sub_mul_matPowerSum_divDiffCoeff]
  · intro _
    rw [divDiffBlock, if_pos rfl, sub_mul_matPowerSum_divDiffCoeff]

end RandomMatrix.TwoMatrixModel.Sanity
