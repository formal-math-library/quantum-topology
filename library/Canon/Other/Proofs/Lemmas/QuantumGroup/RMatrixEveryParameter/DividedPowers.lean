import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Theta
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixWordIndependence
import Canon.Other.Proofs.Lemmas.QuantumGroup.QCommutingPower

/-!
# The quasi-R-matrix in the tensor square of the integral form

The parts of the quasi-R-matrix lie in `U_A ⊗ U_A`, and there its series intertwines the
comultiplications of all divided powers of the `E i` and the `F i` with their conjugates: it does
so in `U ⊗ U`, into which the tensor square of the flat form embeds.

## Main definitions

* `Canon.lusztigForm.formRSeries`: the series in `U_A ⊗ U_A`.
* `Canon.lusztigForm.comulSeriesE`, `Canon.lusztigForm.comulSeriesF`: the comultiplication of a
  divided power, graded by the degree of one of the two factors; `barSeriesE`, `barSeriesF` for
  its conjugate.

## Main statements

* `Canon.lusztigForm.semiconjBy_formRSeries_dividedE`,
  `Canon.lusztigForm.semiconjBy_formRSeries_dividedF`
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon

section Series

variable {σ R : Type*} [Semiring R]

/-- A power of a monomial. -/
private lemma monomial_pow (n : σ →₀ ℕ) (a : R) : ∀ j : ℕ,
    MvPowerSeries.monomial n a ^ j = MvPowerSeries.monomial (j • n) (a ^ j)
  | 0 => by rw [pow_zero, pow_zero, zero_smul]; rfl
  | j + 1 => by rw [pow_succ, monomial_pow n a j, MvPowerSeries.monomial_mul_monomial, ← pow_succ,
      succ_nsmul]

/-- Scalars pass into a monomial. -/
private lemma smul_monomial {K : Type*} [CommSemiring K] [Algebra K R] (c : K) (n : σ →₀ ℕ)
    (a : R) :
    c • MvPowerSeries.monomial n a = MvPowerSeries.monomial n (c • a) := by
  classical
  ext m
  simp [MvPowerSeries.coeff_monomial, apply_ite (c • ·)]

end Series

namespace lusztigForm

open QuantumGroup (quasiRMonomial quasiRPart quasiRSeries
  parameterIsGeneric_qVar qFactorial_ne_zero finite_setOf_sum_wordRoot)
open NegativeHalf (qVar_pow_ne_one)
open LusztigSpecialisation (laurentRCoefficient includeTensor_laurentRCoefficient_smul
  formMonomialE formMonomialF coe_formMonomialE coe_formMonomialF)

attribute [local instance] laurentRatFuncAlgebra scalarTower_generic isFractionRing_laurent
  isDedekindDomain_laurent

variable {I : Type*} (D : CartanDatum I)

/-- The series of the quasi-R-matrix in the tensor square of the form. -/
def formRSeries (word : List I) :
    MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) :=
  fun n => ∑ᶠ m ∈ {m : Fin word.length → ℕ |
      ∑ r, m r • D.wordRoot word r = n.mapRange Nat.cast Nat.cast_zero},
    laurentRCoefficient D word m • (formMonomialE D word m ⊗ₜ formMonomialF D word m)

/-- The comultiplication of `E_i^(r)`, graded by the degree of the first factor. -/
def comulSeriesE (i : I) (r : ℕ) :
    MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) :=
  ∑ j ∈ Finset.range (r + 1), MvPowerSeries.monomial (single i j)
    (((LaurentPolynomial.T ((D.d i : ℤ) * -((j : ℤ) * ((r : ℤ) - j))) : LaurentPolynomial ℚ) •
      dividedE D i j) ⊗ₜ (K D (single i (j : ℤ)) * dividedE D i (r - j)))

/-- The conjugate by the bar involution of the comultiplication of `E_i^(r)`, graded by the degree
of the first factor. -/
def barSeriesE (i : I) (r : ℕ) :
    MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) :=
  ∑ j ∈ Finset.range (r + 1), MvPowerSeries.monomial (single i (r - j))
    (((LaurentPolynomial.T ((D.d i : ℤ) * -((j : ℤ) * ((r : ℤ) - j))) : LaurentPolynomial ℚ) •
      dividedE D i (r - j)) ⊗ₜ (dividedE D i j * K D (single i (-((r - j : ℕ) : ℤ)))))

/-- The comultiplication of `F_i^(r)`, graded by the degree of the second factor. -/
def comulSeriesF (i : I) (r : ℕ) :
    MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) :=
  ∑ j ∈ Finset.range (r + 1), MvPowerSeries.monomial (single i (r - j))
    (((LaurentPolynomial.T ((D.d i : ℤ) * ((j : ℤ) * ((r : ℤ) - j))) : LaurentPolynomial ℚ) •
      (dividedF D i j * K D (single i (-((r - j : ℕ) : ℤ))))) ⊗ₜ dividedF D i (r - j))

/-- The conjugate by the bar involution of the comultiplication of `F_i^(r)`, graded by the degree
of the second factor. -/
def barSeriesF (i : I) (r : ℕ) :
    MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) :=
  ∑ j ∈ Finset.range (r + 1), MvPowerSeries.monomial (single i j)
    (((LaurentPolynomial.T ((D.d i : ℤ) * ((j : ℤ) * ((r : ℤ) - j))) : LaurentPolynomial ℚ) •
      (K D (single i (j : ℤ)) * dividedF D i (r - j))) ⊗ₜ dividedF D i j)

variable {D}

/-- The map to series over `U ⊗ U`. -/
def includeSeries : MvPowerSeries I (lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D) →+*
    MvPowerSeries I (GenericQuantumGroup D ⊗[RatFunc ℚ] GenericQuantumGroup D) :=
  MvPowerSeries.map (HopfSubalgebra.includeTensor (RatFunc ℚ) (lusztigForm D)).toRingHom

/-- The map to series over `U ⊗ U` is injective. -/
lemma includeSeries_injective : Function.Injective (includeSeries (D := D)) := fun _ _ h =>
  MvPowerSeries.ext fun n => HopfSubalgebra.includeTensor_injective (K := RatFunc ℚ) (lusztigForm D)
    (congrArg (MvPowerSeries.coeff n) h)

/-- A scaled monomial in `U ⊗ U`. -/
lemma includeSeries_monomial (n : I →₀ ℕ) (i : I) (z : ℤ) (a b : lusztigForm D) :
    includeSeries (MvPowerSeries.monomial n
      (((LaurentPolynomial.T ((D.d i : ℤ) * z) : LaurentPolynomial ℚ) • a) ⊗ₜ b)) =
      (((qVar ^ D.d i) ^ z : (RatFunc ℚ)ˣ) : RatFunc ℚ) • MvPowerSeries.monomial n
        ((a : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ] (b : GenericQuantumGroup D)) := by
  rw [includeSeries, MvPowerSeries.map_monomial, smul_monomial]
  congr 1
  change HopfSubalgebra.includeTensor (RatFunc ℚ) (lusztigForm D) _ = _
  rw [HopfSubalgebra.includeTensor_tmul, SetLike.val_smul, QuantumGroup.laurent_smul_def,
    rationalLaurentHom_T, zpow_mul, zpow_natCast, smul_tmul']

variable {word : List I}

/-- In `U ⊗ U` the series is that of the quasi-R-matrix. -/
lemma includeSeries_formRSeries (hD : D.IsFiniteType) (hw : D.IsReducedWord word) :
    includeSeries (formRSeries D word) = quasiRSeries D qVar word := by
  refine MvPowerSeries.ext fun n => ?_
  change HopfSubalgebra.includeTensor (RatFunc ℚ) (lusztigForm D) (formRSeries D word n) =
    quasiRPart D qVar word _
  rw [formRSeries, finsum_mem_eq_finite_toFinset_sum _ (finite_setOf_sum_wordRoot hD hw _),
    QuantumGroup.quasiRPart_eq_sum hD hw, map_sum]
  exact Finset.sum_congr rfl fun m _ => includeTensor_laurentRCoefficient_smul m
    (coe_formMonomialE D word m)
    (coe_formMonomialF D word m)

section Images

open QuantumGroup (E F Ki Ki_eq Ki_pow K_neg_pow E_mul_K_zsmul K_zsmul_mul_E K_zsmul_mul_F)

variable (i : I) (r : ℕ)

/-- The comultiplication of a divided power of `E` in `U ⊗ U`. -/
lemma includeSeries_comulSeriesE : includeSeries (comulSeriesE D i r) =
    (qFactorial (qVar ^ D.d i) r)⁻¹ • (MvPowerSeries.monomial (single i 1)
      (E i ⊗ₜ[RatFunc ℚ] Ki i) +
      MvPowerSeries.C ((1 : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ] (E i : GenericQuantumGroup D)))
        ^ r := by
  have h : ((1 : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ] (E i : GenericQuantumGroup D)) *
    (E i ⊗ₜ Ki i) =
      (((qVar ^ D.d i) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((E i ⊗ₜ Ki i) * ((1 : GenericQuantumGroup D) ⊗ₜ E i)) := by
    have e := E_mul_K_zsmul (R := D.rootLattice) (q := qVar) i 1
    rw [one_smul, mul_one] at e
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Ki_eq, e, tmul_smul]
  rw [comulSeriesE, map_sum, inv_qFactorial_smul_add_pow (qVar ^ D.d i) ?_ r fun m _ =>
    qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) m]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [includeSeries_monomial, ← MvPowerSeries.monomial_zero_eq_C]
    simp only [monomial_pow, smul_monomial, MvPowerSeries.monomial_mul_monomial, smul_zero,
      add_zero, smul_single, smul_eq_mul, mul_one, Algebra.TensorProduct.tmul_pow,
      one_pow]
    congr 1
    rw [Subalgebra.coe_mul]
    simp only [dividedE, K, QuantumGroup.dividedE, Ki_pow,
      mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, smul_tmul', tmul_smul,
      mul_one, smul_smul]
    simp [CartanDatum.rootLattice, mul_comm]
    rfl
  · rw [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, smul_monomial, zero_add, add_zero, h]

/-- The conjugate of the comultiplication of a divided power of `E` in `U ⊗ U`. -/
lemma includeSeries_barSeriesE : includeSeries (barSeriesE D i r) =
    (qFactorial (qVar ^ D.d i) r)⁻¹ • (MvPowerSeries.monomial (single i 1)
        (E i ⊗ₜ[RatFunc ℚ] (QuantumGroup.K (-single i (1 : ℤ)) : GenericQuantumGroup D)) +
      MvPowerSeries.C ((1 : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ] (E i : GenericQuantumGroup D)))
        ^ r := by
  have h : ((E i : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ]
    (QuantumGroup.K (-single i (1 : ℤ)) : GenericQuantumGroup D)) *
      ((1 : GenericQuantumGroup D) ⊗ₜ E i) = (((qVar ^ D.d i) ^
        (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        (((1 : GenericQuantumGroup D) ⊗ₜ E i) * (E i ⊗ₜ
          (QuantumGroup.K (-single i (1 : ℤ)) : GenericQuantumGroup D))) := by
    have e := K_zsmul_mul_E (R := D.rootLattice) (q := qVar) i (-1)
    rw [neg_one_smul] at e
    simp only [show D.rootLattice.root i = single i (1 : ℤ) from rfl] at e
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, e, tmul_smul]
    norm_num
  rw [barSeriesE, map_sum, add_comm (MvPowerSeries.monomial _ _),
    inv_qFactorial_smul_add_pow (qVar ^ D.d i) ?_ r fun m _ =>
      qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) m]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [includeSeries_monomial, ← MvPowerSeries.monomial_zero_eq_C]
    simp only [monomial_pow, smul_monomial, MvPowerSeries.monomial_mul_monomial, smul_zero,
      zero_add, smul_single, smul_eq_mul, mul_one, Algebra.TensorProduct.tmul_pow,
      one_pow]
    congr 1
    rw [Subalgebra.coe_mul]
    simp only [dividedE, K, QuantumGroup.dividedE, show
      (QuantumGroup.K (-single i (1 : ℤ)) : GenericQuantumGroup D) ^ (r - j) = _ from
        K_neg_pow (R := D.rootLattice) i (r - j),
      smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, smul_tmul', tmul_smul,
      one_mul, smul_smul]
    simp [CartanDatum.rootLattice, mul_comm]
    rfl
  · rw [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, smul_monomial, zero_add, add_zero, h]

/-- The comultiplication of a divided power of `F` in `U ⊗ U`. -/
lemma includeSeries_comulSeriesF : includeSeries (comulSeriesF D i r) =
    (qFactorial (qVar ^ D.d i) r)⁻¹ • (MvPowerSeries.monomial (single i 1)
        ((QuantumGroup.K (-single i (1 : ℤ)) : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ] F i) +
      MvPowerSeries.C ((F i : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ] (1 : GenericQuantumGroup D)))
        ^ r := by
  have h : ((QuantumGroup.K (-single i (1 : ℤ)) : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ] F i) *
      (F i ⊗ₜ (1 : GenericQuantumGroup D)) = ((((qVar ^ D.d i)⁻¹) ^
        (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((F i ⊗ₜ (1 : GenericQuantumGroup D)) * ((QuantumGroup.K (-single i
          (1 : ℤ)) : GenericQuantumGroup D) ⊗ₜ F i)) := by
    have e := K_zsmul_mul_F (R := D.rootLattice) (q := qVar) i (-1)
    rw [neg_one_smul] at e
    simp only [show D.rootLattice.root i = single i (1 : ℤ) from rfl] at e
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, e, smul_tmul', inv_zpow',
      neg_neg]
    norm_num
  rw [comulSeriesF, map_sum, add_comm (MvPowerSeries.monomial _ _),
    ← qFactorial_inv, inv_qFactorial_smul_add_pow (qVar ^ D.d i)⁻¹ ?_ r fun m _ => by
      rw [qFactorial_inv]; exact qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) m]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [includeSeries_monomial, inv_zpow', neg_neg, ← MvPowerSeries.monomial_zero_eq_C]
    simp only [monomial_pow, smul_monomial, MvPowerSeries.monomial_mul_monomial, smul_zero,
      zero_add, smul_single, smul_eq_mul, mul_one, Algebra.TensorProduct.tmul_pow,
      one_pow]
    congr 1
    rw [Subalgebra.coe_mul]
    simp only [dividedF, K, QuantumGroup.dividedF, qFactorial_inv,
      show (QuantumGroup.K (-single i (1 : ℤ)) : GenericQuantumGroup D) ^ (r - j) = _ from
        K_neg_pow (R := D.rootLattice) i (r - j),
      smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, smul_tmul', tmul_smul,
      one_mul, smul_smul]
    simp [CartanDatum.rootLattice, mul_comm]
    rfl
  · rw [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, smul_monomial, zero_add, add_zero, h]

/-- The conjugate of the comultiplication of a divided power of `F` in `U ⊗ U`. -/
lemma includeSeries_barSeriesF : includeSeries (barSeriesF D i r) =
    (qFactorial (qVar ^ D.d i) r)⁻¹ • (MvPowerSeries.monomial (single i 1)
        (Ki i ⊗ₜ[RatFunc ℚ] F i) +
      MvPowerSeries.C ((F i : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ] (1 : GenericQuantumGroup D)))
        ^ r := by
  have h : ((F i : GenericQuantumGroup D) ⊗ₜ[RatFunc ℚ] (1 : GenericQuantumGroup D)) *
    (Ki i ⊗ₜ F i) =
      ((((qVar ^ D.d i)⁻¹) ^ (-2 : ℤ) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
        ((Ki i ⊗ₜ F i) * (F i ⊗ₜ (1 : GenericQuantumGroup D))) := by
    have e := K_zsmul_mul_F (R := D.rootLattice) (q := qVar) i 1
    rw [one_smul, mul_one] at e
    simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, Ki_eq, e, smul_tmul',
      smul_smul, ← Units.val_mul, inv_zpow', ← zpow_add]
    norm_num
  rw [barSeriesF, map_sum, ← qFactorial_inv,
    inv_qFactorial_smul_add_pow (qVar ^ D.d i)⁻¹ ?_ r fun m _ => by
      rw [qFactorial_inv]; exact qFactorial_ne_zero (parameterIsGeneric_qVar (D := D) i) m]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [includeSeries_monomial, inv_zpow', neg_neg, ← MvPowerSeries.monomial_zero_eq_C]
    simp only [monomial_pow, smul_monomial, MvPowerSeries.monomial_mul_monomial, smul_zero,
      add_zero, smul_single, smul_eq_mul, mul_one, Algebra.TensorProduct.tmul_pow,
      one_pow]
    congr 1
    rw [Subalgebra.coe_mul]
    simp only [dividedF, K, QuantumGroup.dividedF, qFactorial_inv, Ki_pow,
      smul_mul_assoc, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, smul_tmul', tmul_smul,
      mul_one, smul_smul]
    simp [CartanDatum.rootLattice, mul_comm]
    rfl
  · rw [← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.monomial_mul_monomial,
      MvPowerSeries.monomial_mul_monomial, smul_monomial, zero_add, add_zero, h]

end Images

variable (hD : D.IsFiniteType) (hw : D.IsLongestWord word) (i : I) (r : ℕ)

include hD hw

/-- The series intertwines the comultiplication of every divided power of `E i`. -/
theorem semiconjBy_formRSeries_dividedE :
    SemiconjBy (formRSeries D word) (comulSeriesE D i r) (barSeriesE D i r) := by
  refine includeSeries_injective ?_
  rw [map_mul, map_mul, includeSeries_formRSeries hD hw.1, includeSeries_comulSeriesE,
    includeSeries_barSeriesE, mul_smul_comm, smul_mul_assoc]
  exact congrArg _
    ((QuantumGroup.semiconjBy_quasiRSeries_E qVar_pow_ne_one hD hw i).pow_right r).eq

/-- The series intertwines the comultiplication of every divided power of `F i`. -/
theorem semiconjBy_formRSeries_dividedF :
    SemiconjBy (formRSeries D word) (comulSeriesF D i r) (barSeriesF D i r) := by
  refine includeSeries_injective ?_
  rw [map_mul, map_mul, includeSeries_formRSeries hD hw.1, includeSeries_comulSeriesF,
    includeSeries_barSeriesF, mul_smul_comm, smul_mul_assoc]
  exact congrArg _
    ((QuantumGroup.semiconjBy_quasiRSeries_F qVar_pow_ne_one hD hw i).pow_right r).eq

end lusztigForm

end Canon

end
