import Canon.Other.Proofs.Lemmas.QuantumGroup.LongestWord.Weights
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.FormHexagon
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Intertwine
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightTrace

/-!
# The hexagons of the R-matrix at every parameter

The tensor cube of the form acts on a triple tensor product, so the comultiplication of the series
of the quasi-R-matrix has a value there, and the scalar of the weights turns the middle leg
`K (∓β)` into the scalar of the pair next to it. So the R-matrix of `X` and `Y ⊗ Z` is the
product of those of `X`, `Z` and of `X`, `Y`, and symmetrically in the first factor.

## Main definitions

* `Canon.LusztigSpecialisation.tripleAction`: the action of `U_A ⊗ (U_A ⊗ U_A)` on
  `X ⊗ (Y ⊗ Z)`.

## Main statements

* `Canon.LusztigSpecialisation.rMatrixOperator_tensor_right`
* `Canon.LusztigSpecialisation.rMatrixOperator_tensor_left`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finsupp TensorProduct
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

open lusztigForm (FormSquare FormCube formTail formHead formOuter formFirst formLast formMiddle
  formRSeries)
open QuantumGroup (castDegree)

universe u

variable {I : Type} {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ : kˣ}

section Action

variable (X Y Z : FinDimModule k (LusztigSpecialisation D ζ))

/-- An endomorphism of `X ⊗ Z` on the outer factors of `X ⊗ (Y ⊗ Z)`. -/
def outerEnd : Module.End k (X ⊗[k] Z) →ₐ[k] Module.End k (X ⊗[k] (Y ⊗[k] Z)) :=
  ((TensorProduct.leftComm k Y X Z).conjAlgEquiv k).toAlgHom.comp
    (Module.End.lTensorAlgHom k (X ⊗[k] Z) Y)

/-- An endomorphism of `X ⊗ Y` on the first two factors of `X ⊗ (Y ⊗ Z)`. -/
def firstEnd : Module.End k (X ⊗[k] Y) →ₐ[k] Module.End k (X ⊗[k] (Y ⊗[k] Z)) :=
  ((TensorProduct.assoc k X Y Z).conjAlgEquiv k).toAlgHom.comp
    (Module.End.rTensorAlgHom k (X ⊗[k] Y) Z)

/-- An endomorphism of `Y ⊗ Z` on the last two factors of `X ⊗ (Y ⊗ Z)`. -/
def lastEnd : Module.End k (Y ⊗[k] Z) →ₐ[k] Module.End k (X ⊗[k] (Y ⊗[k] Z)) :=
  Module.End.lTensorAlgHom k (Y ⊗[k] Z) X

/-- The action of the tensor cube of the form on `X ⊗ (Y ⊗ Z)`. -/
def tripleAction : FormCube D →+* Module.End k (X ⊗[k] (Y ⊗[k] Z)) :=
  letI : Algebra (LaurentPolynomial ℚ) (Module.End k (X ⊗[k] (Y ⊗[k] Z))) :=
    RingHom.toAlgebra' ((algebraMap k _).comp (evalLaurent ζ)) fun c x => Algebra.commutes _ x
  let f : lusztigForm D →ₐ[LaurentPolynomial ℚ] Module.End k (X ⊗[k] (Y ⊗[k] Z)) :=
    AlgHom.mk' ((((Module.End.rTensorAlgHom k X (Y ⊗[k] Z)).comp
        (Algebra.lsmul k k X : LusztigSpecialisation D ζ →ₐ[k] Module.End k X)).toRingHom).comp
          (ofForm D ζ)) fun c u => by
      rw [Algebra.smul_def (A := Module.End k (X ⊗[k] (Y ⊗[k] Z))),
        RingHom.algebraMap_toAlgebra']
      simp [ofForm_smul, Algebra.algebraMap_eq_smul_one]
  let g : FormSquare D →ₐ[LaurentPolynomial ℚ] Module.End k (X ⊗[k] (Y ⊗[k] Z)) :=
    AlgHom.mk' ((lastEnd X Y Z).toRingHom.comp (pairAction D ζ Y Z)) fun c u => by
      rw [Algebra.smul_def (A := Module.End k (X ⊗[k] (Y ⊗[k] Z))),
        RingHom.algebraMap_toAlgebra']
      simp [pairAction_smul, Algebra.algebraMap_eq_smul_one]
  (Algebra.TensorProduct.lift f g fun _ z => TensorProduct.ext' fun _ _ => rfl).toRingHom

variable {X Y Z}

/-- `outerEnd f` acts on the outer factors. -/
@[simp] lemma outerEnd_tmul (f : Module.End k (X ⊗[k] Z)) (x : X) (y : Y) (z : Z) :
    outerEnd X Y Z f (x ⊗ₜ (y ⊗ₜ z)) =
      TensorProduct.leftComm k Y X Z (y ⊗ₜ f (x ⊗ₜ z)) := rfl

/-- `firstEnd f` acts on the first two factors. -/
@[simp] lemma firstEnd_tmul (f : Module.End k (X ⊗[k] Y)) (x : X) (y : Y) (z : Z) :
    firstEnd X Y Z f (x ⊗ₜ (y ⊗ₜ z)) = TensorProduct.assoc k X Y Z (f (x ⊗ₜ y) ⊗ₜ z) := rfl

/-- `lastEnd f` acts on the last two factors. -/
@[simp] lemma lastEnd_tmul (f : Module.End k (Y ⊗[k] Z)) (x : X) (t : Y ⊗[k] Z) :
    lastEnd X Y Z f (x ⊗ₜ t) = x ⊗ₜ f t := rfl

/-- The action of a pure tensor. -/
@[simp] lemma tripleAction_tmul (a : lusztigForm D) (c : FormSquare D) (x : X) (t : Y ⊗[k] Z) :
    tripleAction X Y Z (a ⊗ₜ c) (x ⊗ₜ t) =
      (ofForm D ζ a • x) ⊗ₜ[k] pairAction D ζ Y Z c t := by
  simp only [tripleAction, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.TensorProduct.lift_tmul]
  rfl

/-- The coproduct in the second leg acts through the module `Y ⊗ Z`. -/
lemma tripleAction_formTail (c : FormSquare D) :
    tripleAction X Y Z (formTail D c) = pairAction D ζ X (Y ⊗ Z : FinDimModule k _) c := by
  refine TensorProduct.ext' fun x t => ?_
  induction c using TensorProduct.induction_on with
  | zero => simp
  | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a b =>
    refine (tripleAction_tmul a _ x t).trans
      (Eq.trans ?_ (pairAction_tmul (W := (Y ⊗ Z : FinDimModule k _)) a b x t).symm)
    exact congrArg _ (LinearMap.congr_fun (action_ofForm_eq_pairAction (X := Y) (Y := Z) b) t).symm

/-- The coproduct in the first leg acts through the module `X ⊗ Y`. -/
lemma tripleAction_formHead (c : FormSquare D) :
    tripleAction X Y Z (formHead D c) = ((TensorProduct.assoc k X Y Z).conjAlgEquiv k)
      (pairAction D ζ (X ⊗ Y : FinDimModule k _) Z c) := by
  refine TensorProduct.ext' fun x t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => simp only [tmul_add, map_add, h, h']
  | tmul y z =>
    rw [LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.assoc_symm_tmul]
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul a b =>
      rw [pairAction_tmul (V := (X ⊗ Y : FinDimModule k _)) (W := Z) a b (x ⊗ₜ y) z]
      change _ = TensorProduct.assoc k X Y Z
        ((X ⊗ Y : FinDimModule k _).action (ofForm D ζ a) (x ⊗ₜ[k] y) ⊗ₜ[k] (ofForm D ζ b • z))
      rw [LinearMap.congr_fun (action_ofForm_eq_pairAction (X := X) (Y := Y) a) (x ⊗ₜ[k] y),
        formHead, AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        Bialgebra.comulAlgHom_apply, AlgEquiv.coe_toAlgHom]
      generalize Coalgebra.comul (R := LaurentPolynomial ℚ) a = e
      induction e using TensorProduct.induction_on with
      | zero => simp
      | add e e' h h' =>
        simp only [add_tmul, map_add, LinearMap.add_apply, h, h']
      | tmul e e' => simp; rfl

/-- A tensor in the outer legs acts on the outer factors. -/
lemma tripleAction_formOuter (c : FormSquare D) :
    tripleAction X Y Z (formOuter D c) = outerEnd X Y Z (pairAction D ζ X Z c) := by
  refine TensorProduct.ext' fun x t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => simp only [tmul_add, map_add, h, h']
  | tmul y z =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul a b => simp [formOuter]

/-- A tensor in the first two legs acts on the first two factors. -/
lemma tripleAction_formFirst (c : FormSquare D) :
    tripleAction X Y Z (formFirst D c) = firstEnd X Y Z (pairAction D ζ X Y c) := by
  refine TensorProduct.ext' fun x t => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => simp only [tmul_add, map_add, h, h']
  | tmul y z =>
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul a b => simp [formFirst]

/-- A tensor in the last two legs acts on the last two factors. -/
lemma tripleAction_formLast (c : FormSquare D) :
    tripleAction X Y Z (formLast D c) = lastEnd X Y Z (pairAction D ζ Y Z c) := by
  refine TensorProduct.ext' fun x t => ?_
  simp [formLast]

/-- `K (σ p)` in the middle leg multiplies a vector of middle weight `ν` by `ζ^⟨ν, σ p⟩`. -/
lemma tripleAction_formMiddle {ν : I → ℤ} (p : I →₀ ℕ) (σ : (I →₀ ℕ) →+ (I →₀ ℤ)) (x : X)
    {y : Y} (hy : y ∈ weightSpace D ζ Y ν) (z : Z) :
    tripleAction X Y Z (formMiddle D σ (Multiplicative.ofAdd p)) (x ⊗ₜ (y ⊗ₜ z)) =
      ((ζ ^ D.weightPairing ν (σ p) : kˣ) : k) • (x ⊗ₜ (y ⊗ₜ z)) := by
  simp [formMiddle, ofForm_K_smul_of_mem hy, ← TensorProduct.smul_tmul' (R' := k),
    TensorProduct.tmul_smul]

end Action

variable [Fintype I] {s : kˣ}

/-- The power of `s` at the exponent of two weights. -/
abbrev weightFactor (s : kˣ) (μ ν : I → ℤ) : k :=
  ((s ^ (D.symmetriserGcd * D.weightExponent μ ν) : kˣ) : k)

omit [CharZero k] in
/-- The factor is multiplicative in the first weight. -/
lemma weightFactor_add_left (μ μ' ν : I → ℤ) :
    weightFactor (D := D) s (μ + μ') ν =
      weightFactor (D := D) s μ ν * weightFactor (D := D) s μ' ν := by
  simp only [weightFactor]
  rw [D.weightExponent_add_left, mul_add, zpow_add, Units.val_mul]

omit [CharZero k] in
/-- The factor is multiplicative in the second weight. -/
lemma weightFactor_add_right (μ ν ν' : I → ℤ) :
    weightFactor (D := D) s μ (ν + ν') =
      weightFactor (D := D) s μ ν * weightFactor (D := D) s μ ν' := by
  simp only [weightFactor]
  rw [D.weightExponent_add_right, mul_add, zpow_add, Units.val_mul]

variable (hD : D.IsFiniteType) (hs : s ^ D.weightDenominator = ζ)

include hD hs

omit [CharZero k] in
/-- Against a root the factor is a power of `ζ`. -/
lemma weightFactor_rootHom_right (μ : I → ℤ) (δ : I →₀ ℤ) :
    weightFactor (D := D) s μ (D.weightLattice.rootHom δ) =
      ((ζ ^ D.weightPairing μ δ : kˣ) : k) := by
  simp only [weightFactor]
  rw [hD.gcd_mul_weightExponent_rootHom, zpow_mul, zpow_natCast, hs]

variable {X Y Z : FinDimModule k (LusztigSpecialisation D ζ)}
  (hX : IsTypeOne D ζ X) (hY : IsTypeOne D ζ Y) (hZ : IsTypeOne D ζ Z)
  {word : List I} (hword : D.IsLongestWord word)

/-- A part of `Θ₁₃'` followed by the weights of `X` and `Y ⊗ Z`. -/
private lemma weightScalar_right_mul_outer {δ : I →₀ ℤ} {a b : lusztigForm D}
    (ha : IsHomogeneous D a δ) (hb : IsHomogeneous D b (-δ)) {σ : (I →₀ ℕ) →+ (I →₀ ℤ)}
    {p : I →₀ ℕ} (hp : σ p = -δ) :
    (weightScalar (W := (Y ⊗ Z : FinDimModule k _)) hX (isTypeOne_tensor hY hZ)
        (weightFactor (D := D) s) : Module.End k (X ⊗[k] (Y ⊗[k] Z))) *
        (outerEnd X Y Z (pairAction D ζ X Z (a ⊗ₜ b)) *
          tripleAction X Y Z (formMiddle D σ (Multiplicative.ofAdd p))) =
      outerEnd X Y Z (weightScalar hX hZ (weightFactor (D := D) s) *
        pairAction D ζ X Z (a ⊗ₜ b)) *
        firstEnd X Y Z (weightScalar hX hY (weightFactor (D := D) s)) := by
  refine ext_weight_tmul₃' hX hY hZ fun μ x hx ν y hy τ z hz => ?_
  have hx' := ofForm_smul_mem_weightSpace_add ha hx
  have hz' := ofForm_smul_mem_weightSpace_add hb hz
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    tripleAction_formMiddle p σ x hy z, firstEnd_tmul, weightScalar_tmul hX hY _ hx hy, hp]
  simp only [map_smul, ← TensorProduct.smul_tmul' (R' := k), TensorProduct.assoc_tmul,
    outerEnd_tmul,
    Module.End.mul_apply, pairAction_tmul, TensorProduct.leftComm_tmul,
    weightScalar_tmul hX hZ _ hx' hz', TensorProduct.tmul_smul]
  rw [weightScalar_tmul hX (isTypeOne_tensor hY hZ) _ hx' (tmul_mem_weightSpace hy hz')]
  simp only [smul_smul]
  congr 1
  have e : weightFactor (D := D) s (D.weightLattice.rootHom δ) ν *
      ((ζ ^ D.weightPairing ν (-δ) : kˣ) : k) = 1 := by
    simp only [weightFactor]
    rw [D.weightExponent_comm, hD.gcd_mul_weightExponent_rootHom, zpow_mul, zpow_natCast, hs,
      map_neg, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
  rw [weightFactor_add_right _ ν, weightFactor_add_left μ _ ν]
  linear_combination (weightFactor (D := D) s μ ν *
    weightFactor (D := D) s (μ + D.weightLattice.rootHom δ) (τ + D.weightLattice.rootHom (-δ))) * e

/-- A part of `Θ₁₃''` followed by the weights of `X ⊗ Y` and `Z`. -/
private lemma weightScalar_left_mul_outer {δ : I →₀ ℤ} {a b : lusztigForm D}
    (ha : IsHomogeneous D a δ) (hb : IsHomogeneous D b (-δ)) {σ : (I →₀ ℕ) →+ (I →₀ ℤ)}
    {p : I →₀ ℕ} (hp : σ p = δ) :
    (TensorProduct.assoc k X Y Z).conjAlgEquiv k
          (weightScalar (V := (X ⊗ Y : FinDimModule k _)) (isTypeOne_tensor hX hY) hZ
            (weightFactor (D := D) s)) *
        (outerEnd X Y Z (pairAction D ζ X Z (a ⊗ₜ b)) *
          tripleAction X Y Z (formMiddle D σ (Multiplicative.ofAdd p))) =
      outerEnd X Y Z (weightScalar hX hZ (weightFactor (D := D) s) *
        pairAction D ζ X Z (a ⊗ₜ b)) *
        lastEnd X Y Z (weightScalar hY hZ (weightFactor (D := D) s)) := by
  refine ext_weight_tmul₃' hX hY hZ fun μ x hx ν y hy τ z hz => ?_
  have hx' := ofForm_smul_mem_weightSpace_add ha hx
  have hz' := ofForm_smul_mem_weightSpace_add hb hz
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
    tripleAction_formMiddle p σ x hy z, lastEnd_tmul, weightScalar_tmul hY hZ _ hy hz, hp]
  simp only [map_smul, outerEnd_tmul, LinearEquiv.conjAlgEquiv_apply_apply,
    Module.End.mul_apply, pairAction_tmul, TensorProduct.leftComm_tmul,
    weightScalar_tmul hX hZ _ hx' hz', TensorProduct.tmul_smul, TensorProduct.assoc_symm_tmul]
  rw [weightScalar_tmul (isTypeOne_tensor hX hY) hZ _ (tmul_mem_weightSpace hx' hy) hz']
  simp only [map_smul, smul_smul]
  congr 1
  have e : weightFactor (D := D) s ν (D.weightLattice.rootHom (-δ)) *
      ((ζ ^ D.weightPairing ν δ : kˣ) : k) = 1 := by
    rw [weightFactor_rootHom_right hD hs, map_neg, ← Units.val_mul, ← zpow_add, neg_add_cancel,
      zpow_zero, Units.val_one]
  rw [weightFactor_add_left _ ν, weightFactor_add_right ν τ]
  linear_combination (weightFactor (D := D) s ν τ *
    weightFactor (D := D) s (μ + D.weightLattice.rootHom δ) (τ + D.weightLattice.rootHom (-δ))) * e

omit hD hs in
/-- A family of operators summed against a finite set containing the acting coefficients. -/
private lemma finsum_outer (hD : D.IsFiniteType) (hword : D.IsLongestWord word)
    (hX : IsTypeOne D ζ X) (σ : (I →₀ ℕ) →+ (I →₀ ℤ)) :
    (Function.support fun n => tripleAction X Y Z
      (MvPowerSeries.coeff n (lusztigForm.formOuterSeries D σ (formRSeries D word)))).Finite ∧
    ∀ C : Module.End k (X ⊗[k] (Y ⊗[k] Z)), ∀ P : Module.End k (X ⊗[k] Z),
    ∀ Q : Module.End k (X ⊗[k] (Y ⊗[k] Z)),
      (∀ p, C * tripleAction X Y Z
          (MvPowerSeries.coeff p (lusztigForm.formOuterSeries D σ (formRSeries D word))) =
        outerEnd X Y Z (P * seriesCoeff D ζ X Z (formRSeries D word) p) * Q) →
      C * ∑ᶠ n, tripleAction X Y Z
          (MvPowerSeries.coeff n (lusztigForm.formOuterSeries D σ (formRSeries D word))) =
        outerEnd X Y Z (P * seriesAction D ζ X Z (formRSeries D word)) * Q := by
  have hfin := finite_seriesCoeff_formRSeries (W := Z) hD hword hX
  have hsub : (Function.support fun n => tripleAction X Y Z
      (MvPowerSeries.coeff n (lusztigForm.formOuterSeries D σ (formRSeries D word)))) ⊆
      ↑hfin.toFinset := fun n hn => hfin.mem_toFinset.2 fun h0 => hn (by
    simp only [lusztigForm.formOuterSeries, coeff_characterTwist, map_mul,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, tripleAction_formOuter]
    rw [show pairAction D ζ X Z (MvPowerSeries.coeff n (formRSeries D word)) = 0 from h0,
      map_zero, zero_mul])
  refine ⟨hfin.toFinset.finite_toSet.subset hsub, fun C P Q h => ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsub, seriesAction, finsum_eq_sum _ hfin, Finset.mul_sum,
    Finset.mul_sum, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => h p

omit [Fintype I] hs in
include hword in
/-- A coefficient of the series is a combination of pairs of opposite degrees. -/
private lemma coeff_formRSeries_eq_sum (p : I →₀ ℕ) :
    ∃ S : Finset (Fin word.length → ℕ), MvPowerSeries.coeff p (formRSeries D word) =
        ∑ m ∈ S, laurentRCoefficient D word m • (formMonomialE D word m ⊗ₜ formMonomialF D word m) ∧
      ∀ m ∈ S, IsHomogeneous D (formMonomialE D word m) (castDegree p) ∧
        IsHomogeneous D (formMonomialF D word m) (-castDegree p) := by
  refine ⟨(QuantumGroup.finite_setOf_sum_wordRoot hD hword.1 (castDegree p)).toFinset, ?_,
    fun m hm => ?_⟩
  · rw [QuantumGroup.castDegree_apply]
    exact finsum_mem_eq_finite_toFinset_sum _ _
  · have e := (Set.Finite.mem_toFinset _).1 hm
    exact ⟨e ▸ isHomogeneous_formMonomialE hD hword.1 m,
      e ▸ isHomogeneous_formMonomialF hD hword.1 m⟩

include hword

omit hs in
include hX in
/-- The value of the series on `X` and `Y ⊗ Z`. -/
private lemma seriesAction_tensor_right :
    seriesAction D ζ X (Y ⊗ Z : FinDimModule k _) (formRSeries D word) =
      (∑ᶠ n, tripleAction X Y Z (MvPowerSeries.coeff n
        (lusztigForm.formOuterSeries D (-castDegree) (formRSeries D word)))) *
        firstEnd X Y Z (seriesAction D ζ X Y (formRSeries D word)) := by
  obtain ⟨hfin, -⟩ := finsum_outer (Y := Y) (Z := Z) hD hword hX (-castDegree)
  have hY' := finite_seriesCoeff_formRSeries (W := Y) hD hword hX
  have e : ∀ n, tripleAction X Y Z (MvPowerSeries.coeff n
      (MvPowerSeries.map (formFirst D).toRingHom (formRSeries D word))) =
        firstEnd X Y Z (seriesCoeff D ζ X Y (formRSeries D word) n) := fun n => by
    rw [MvPowerSeries.coeff_map]
    exact tripleAction_formFirst _
  rw [seriesAction, seriesAction, finsum_eq_sum _ hY', map_sum,
    ← finsum_eq_sum_of_support_subset _ (s := hY'.toFinset) fun n hn => hY'.mem_toFinset.2
      fun h0 => hn ((congrArg _ h0).trans (map_zero _)),
    ← finsum_congr e]
  refine Eq.trans ?_ (finsum_map_coeff_mul (A := FormCube D) (tripleAction X Y Z) hfin
    (hY'.subset fun n hn h0 => hn ((e n).trans ((congrArg _ h0).trans (map_zero _)))))
  rw [← lusztigForm.map_formTail_formRSeries hD hword]
  refine finsum_congr fun n => ?_
  rw [MvPowerSeries.coeff_map]
  exact (tripleAction_formTail _).symm

/-- The R-matrix of `X` and `Y ⊗ Z`. -/
theorem rMatrixOperator_tensor_right :
    (rMatrixOperator (W := (Y ⊗ Z : FinDimModule k _)) word s hX (isTypeOne_tensor hY hZ) :
        Module.End k (X ⊗[k] (Y ⊗[k] Z))) =
      outerEnd X Y Z (rMatrixOperator word s hX hZ) *
        firstEnd X Y Z (rMatrixOperator word s hX hY) := by
  obtain ⟨-, hsum⟩ := finsum_outer (Y := Y) (Z := Z) hD hword hX (-castDegree)
  rw [rMatrixOperator, rMatrixOperator, rMatrixOperator, seriesAction_tensor_right hD hX hword,
    ← mul_assoc, map_mul (firstEnd X Y Z), ← mul_assoc]
  congr 1
  refine hsum _ _ _ fun p => ?_
  obtain ⟨S, hS, hdeg⟩ := coeff_formRSeries_eq_sum hD hword p
  simp only [lusztigForm.formOuterSeries, coeff_characterTwist, map_mul, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, tripleAction_formOuter, seriesCoeff]
  simp only [hS, map_sum, pairAction_smul, map_smul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [smul_mul_assoc, mul_smul_comm]
  rw [← map_mul]
  congr 1
  exact weightScalar_right_mul_outer hD hs hX hY hZ (hdeg m hm).1 (hdeg m hm).2
    (σ := -castDegree) (p := p) rfl

omit hs in
include hX hY in
/-- The value of the series on `X ⊗ Y` and `Z`. -/
private lemma seriesAction_tensor_left :
    (TensorProduct.assoc k X Y Z).conjAlgEquiv k
        (seriesAction D ζ (X ⊗ Y : FinDimModule k _) Z (formRSeries D word)) =
      (∑ᶠ n, tripleAction X Y Z (MvPowerSeries.coeff n
        (lusztigForm.formOuterSeries D castDegree (formRSeries D word)))) *
        lastEnd X Y Z (seriesAction D ζ Y Z (formRSeries D word)) := by
  obtain ⟨hfin, -⟩ := finsum_outer (Y := Y) (Z := Z) hD hword hX castDegree
  have hXY := finite_seriesCoeff_formRSeries (W := Z) hD hword (isTypeOne_tensor hX hY)
  have hY' := finite_seriesCoeff_formRSeries (W := Z) hD hword hY
  have e : ∀ n, tripleAction X Y Z (MvPowerSeries.coeff n
      (MvPowerSeries.map (formLast D).toRingHom (formRSeries D word))) =
        lastEnd X Y Z (seriesCoeff D ζ Y Z (formRSeries D word) n) := fun n => by
    rw [MvPowerSeries.coeff_map]
    exact tripleAction_formLast _
  rw [seriesAction, seriesAction, finsum_eq_sum _ hY', map_sum (lastEnd X Y Z),
    ← finsum_eq_sum_of_support_subset _ (s := hY'.toFinset) fun n hn => hY'.mem_toFinset.2
      fun h0 => hn ((congrArg _ h0).trans (map_zero _)),
    ← finsum_congr e]
  refine Eq.trans ?_ (finsum_map_coeff_mul (A := FormCube D) (tripleAction X Y Z) hfin
    (hY'.subset fun n hn h0 => hn ((e n).trans ((congrArg _ h0).trans (map_zero _)))))
  rw [← lusztigForm.map_formHead_formRSeries hD hword, finsum_eq_sum _ hXY, map_sum,
    ← finsum_eq_sum_of_support_subset _ (s := hXY.toFinset) fun n hn => hXY.mem_toFinset.2
      fun h0 => hn ((congrArg _ h0).trans (map_zero _))]
  refine finsum_congr fun n => ?_
  rw [MvPowerSeries.coeff_map]
  exact (tripleAction_formHead _).symm

/-- The R-matrix of `X ⊗ Y` and `Z`. -/
theorem rMatrixOperator_tensor_left :
    (TensorProduct.assoc k X Y Z).conjAlgEquiv k
        (rMatrixOperator (V := (X ⊗ Y : FinDimModule k _)) word s (isTypeOne_tensor hX hY) hZ) =
      outerEnd X Y Z (rMatrixOperator word s hX hZ) *
        lastEnd X Y Z (rMatrixOperator word s hY hZ) := by
  obtain ⟨-, hsum⟩ := finsum_outer (Y := Y) (Z := Z) hD hword hX castDegree
  rw [rMatrixOperator, rMatrixOperator, rMatrixOperator, map_mul,
    seriesAction_tensor_left hD hX hY hword, ← mul_assoc, map_mul (lastEnd X Y Z), ← mul_assoc]
  congr 1
  refine hsum _ _ _ fun p => ?_
  obtain ⟨S, hS, hdeg⟩ := coeff_formRSeries_eq_sum hD hword p
  simp only [lusztigForm.formOuterSeries, coeff_characterTwist, map_mul, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, tripleAction_formOuter, seriesCoeff]
  simp only [hS, map_sum, pairAction_smul, map_smul, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [smul_mul_assoc, mul_smul_comm]
  rw [← map_mul]
  congr 1
  exact weightScalar_left_mul_outer hD hs hX hY hZ (hdeg m hm).1 (hdeg m hm).2
    (σ := castDegree) (p := p) rfl

end Canon.LusztigSpecialisation

end
