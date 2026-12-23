import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.DividedPowers
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Hexagon

/-!
# The comultiplication of the quasi-R-matrix in the integral form

The identities for `(1 ⊗ Δ) Θ` and `(Δ ⊗ 1) Θ` hold in `U_A ⊗ (U_A ⊗ U_A)`, as it embeds into
`U ⊗ (U ⊗ U)`.

## Main statements

* `Canon.lusztigForm.map_formTail_formRSeries`, `Canon.lusztigForm.map_formHead_formRSeries`
-/

noncomputable section

open Finsupp TensorProduct

namespace Canon.lusztigForm

open QuantumGroup (castDegree outerSeries comulTail comulHead quasiRSeries)
open NegativeHalf (qVar_pow_ne_one)

attribute [local instance] laurentRatFuncAlgebra scalarTower_generic isFractionRing_laurent
  isDedekindDomain_laurent

variable {I : Type*} (D : CartanDatum I)

/-- The tensor square of the form. -/
abbrev FormSquare := lusztigForm D ⊗[LaurentPolynomial ℚ] lusztigForm D

/-- The tensor cube of the form. -/
abbrev FormCube := lusztigForm D ⊗[LaurentPolynomial ℚ] FormSquare D

/-- `a ⊗ b ↦ a ⊗ Δ b`. -/
def formTail : FormSquare D →ₐ[LaurentPolynomial ℚ] FormCube D :=
  Algebra.TensorProduct.map (AlgHom.id _ _)
    (Bialgebra.comulAlgHom (LaurentPolynomial ℚ) (lusztigForm D))

/-- `a ⊗ b ↦ Δ a ⊗ b`. -/
def formHead : FormSquare D →ₐ[LaurentPolynomial ℚ] FormCube D :=
  (Algebra.TensorProduct.assoc (LaurentPolynomial ℚ) (LaurentPolynomial ℚ) (LaurentPolynomial ℚ)
      (lusztigForm D) (lusztigForm D) (lusztigForm D)).toAlgHom.comp
    (Algebra.TensorProduct.map (Bialgebra.comulAlgHom (LaurentPolynomial ℚ) (lusztigForm D))
      (AlgHom.id _ _))

/-- `a ⊗ b ↦ a ⊗ (1 ⊗ b)`. -/
def formOuter : FormSquare D →ₐ[LaurentPolynomial ℚ] FormCube D :=
  Algebra.TensorProduct.map (AlgHom.id _ _) Algebra.TensorProduct.includeRight

/-- `a ⊗ b ↦ a ⊗ (b ⊗ 1)`. -/
def formFirst : FormSquare D →ₐ[LaurentPolynomial ℚ] FormCube D :=
  Algebra.TensorProduct.map (AlgHom.id _ _) Algebra.TensorProduct.includeLeft

/-- `a ⊗ b ↦ 1 ⊗ (a ⊗ b)`. -/
def formLast : FormSquare D →ₐ[LaurentPolynomial ℚ] FormCube D :=
  Algebra.TensorProduct.includeRight

/-- `n ↦ 1 ⊗ (K (s n) ⊗ 1)`. -/
def formMiddle (s : (I →₀ ℕ) →+ (I →₀ ℤ)) : Multiplicative (I →₀ ℕ) →* FormCube D where
  toFun n := 1 ⊗ₜ (K D (s n.toAdd) ⊗ₜ 1)
  map_one' := by
    rw [show K D (s (1 : Multiplicative (I →₀ ℕ)).toAdd) = 1 from
      Subtype.ext (by simp [K, QuantumGroup.K_zero])]
    rfl
  map_mul' m n := by
    rw [show K D (s (m * n).toAdd) = K D (s m.toAdd) * K D (s n.toAdd) from
      Subtype.ext (by simp [K, QuantumGroup.K_mul_K])]
    simp [Algebra.TensorProduct.tmul_mul_tmul]

/-- `K (s n)` in the middle leg commutes with the outer legs of the integral form. -/
lemma commute_formOuter_formMiddle (s : (I →₀ ℕ) →+ (I →₀ ℤ)) (z : FormSquare D)
    (n : Multiplicative (I →₀ ℕ)) : Commute (formOuter D z) (formMiddle D s n) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add]; exact ha.add_left hb
  | tmul a b =>
    simp [Commute, SemiconjBy, formOuter, formMiddle, Algebra.TensorProduct.tmul_mul_tmul]

/-- The series with the middle legs twisted by `n ↦ K (s n)`. -/
def formOuterSeries (s : (I →₀ ℕ) →+ (I →₀ ℤ)) :
    MvPowerSeries I (FormSquare D) →+* MvPowerSeries I (FormCube D) :=
  characterTwist (formOuter D).toRingHom (formMiddle D s) (commute_formOuter_formMiddle D s)

/-- The map into the tensor cube of the quantum group respects products. -/
lemma includeTensor₃_mul (a b : FormCube D) :
    HopfSubalgebra.includeTensor₃ (RatFunc ℚ) (lusztigForm D) (a * b) =
      HopfSubalgebra.includeTensor₃ (RatFunc ℚ) (lusztigForm D) a *
        HopfSubalgebra.includeTensor₃ (RatFunc ℚ) (lusztigForm D) b := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | add a a' h h' => rw [add_mul, map_add, h, h', map_add, add_mul]
  | tmul x u =>
    induction b using TensorProduct.induction_on with
    | zero => simp
    | add b b' h h' => rw [mul_add, map_add, h, h', map_add, mul_add]
    | tmul y v =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, HopfSubalgebra.includeTensor₃_tmul,
        HopfSubalgebra.includeTensor₃_tmul, HopfSubalgebra.includeTensor₃_tmul, map_mul,
        Subalgebra.coe_mul,
        Algebra.TensorProduct.tmul_mul_tmul]

/-- The map `U_A ⊗ (U_A ⊗ U_A) → U ⊗ (U ⊗ U)`. -/
def includeCube : FormCube D →+* QuantumGroup.ThreeLegs D qVar where
  toFun := HopfSubalgebra.includeTensor₃ (RatFunc ℚ) (lusztigForm D)
  map_one' := by
    rw [Algebra.TensorProduct.one_def, HopfSubalgebra.includeTensor₃_tmul, map_one]
    rfl
  map_mul' := includeTensor₃_mul D
  map_zero' := map_zero _
  map_add' := map_add _

variable {D}

/-- The inclusion in the quantum group takes twisted integral series to twisted series. -/
lemma includeCube_formOuterSeries (s : (I →₀ ℕ) →+ (I →₀ ℤ)) (f : MvPowerSeries I (FormSquare D)) :
    MvPowerSeries.map (includeCube D) (formOuterSeries D s f) =
      outerSeries D qVar s (includeSeries f) := by
  refine map_characterTwist _ _ (fun z => ?_) (fun n => ?_) f
  · change includeCube D (formOuter D z) =
      QuantumGroup.outerLegs D qVar (HopfSubalgebra.includeTensor (RatFunc ℚ) (lusztigForm D) z)
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b => rfl
  · rfl

/-- The map to series over `U ⊗ (U ⊗ U)` is injective. -/
lemma map_includeCube_injective :
    Function.Injective (MvPowerSeries.map (σ := I) (R := FormCube D)
      (S := QuantumGroup.ThreeLegs D qVar) (includeCube D)) := fun _ _ h =>
  MvPowerSeries.ext fun n => HopfSubalgebra.includeTensor₃_injective (K := RatFunc ℚ)
    (lusztigForm D)
    (congrArg (MvPowerSeries.coeff n) h)

variable (hD : D.IsFiniteType) {word : List I} (hw : D.IsLongestWord word)

include hD hw

/-- `(1 ⊗ Δ) Θ = Θ₁₃' Θ₁₂` in the integral form. -/
theorem map_formTail_formRSeries :
    MvPowerSeries.map (formTail D).toRingHom (formRSeries D word) =
      formOuterSeries D (-castDegree) (formRSeries D word) *
        MvPowerSeries.map (formFirst D).toRingHom (formRSeries D word) := by
  refine map_includeCube_injective ?_
  rw [map_mul, includeCube_formOuterSeries, includeSeries_formRSeries hD hw.1]
  convert QuantumGroup.map_comulTail_quasiRSeries qVar_pow_ne_one hD hw using 2
  all_goals
    rw [← includeSeries_formRSeries hD hw.1]
    refine MvPowerSeries.ext fun n => ?_
    simp only [includeSeries, MvPowerSeries.coeff_map]
    generalize MvPowerSeries.coeff n (formRSeries D word) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      first
      | rfl
      | exact congrArg ((a : GenericQuantumGroup D) ⊗ₜ ·) (includeTensor_comul D b)

/-- `(Δ ⊗ 1) Θ = Θ₁₃'' Θ₂₃` in the integral form. -/
theorem map_formHead_formRSeries :
    MvPowerSeries.map (formHead D).toRingHom (formRSeries D word) =
      formOuterSeries D castDegree (formRSeries D word) *
        MvPowerSeries.map (formLast D).toRingHom (formRSeries D word) := by
  refine map_includeCube_injective ?_
  rw [map_mul, includeCube_formOuterSeries, includeSeries_formRSeries hD hw.1]
  convert QuantumGroup.map_comulHead_quasiRSeries qVar_pow_ne_one hD hw using 2
  all_goals
    rw [← includeSeries_formRSeries hD hw.1]
    refine MvPowerSeries.ext fun n => ?_
    simp only [includeSeries, MvPowerSeries.coeff_map]
    generalize MvPowerSeries.coeff n (formRSeries D word) = z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul a b =>
      first
      | rfl
      | change includeCube D ((Algebra.TensorProduct.assoc _ _ _ _ _ _)
            (Coalgebra.comul (R := LaurentPolynomial ℚ) a ⊗ₜ b)) =
          (Algebra.TensorProduct.assoc _ _ _ _ _ _)
            (Coalgebra.comul (R := RatFunc ℚ) (a : GenericQuantumGroup D) ⊗ₜ
              (b : GenericQuantumGroup D))
        rw [← includeTensor_comul D a]
        generalize Coalgebra.comul (R := LaurentPolynomial ℚ) a = c
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add c d hc hd => simp only [add_tmul, map_add, hc, hd]
        | tmul c d => rfl

end Canon.lusztigForm

end
