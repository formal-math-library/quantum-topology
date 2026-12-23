import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.SpecialisedHexagon
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixEveryParameter.Twist

/-!
# The braiding of the R-matrix at every parameter

The swaps after the R-matrix are natural in both modules and satisfy the two hexagons, so they
braid every class of finite-dimensional modules of type one that is closed under tensor products.

## Main definitions

* `Canon.LusztigSpecialisation.rMatrixBraided`: the braided category of such a class.

## Main statements

* `Canon.LusztigSpecialisation.isRMatrixCommutor_rMatrixBraided`
-/

noncomputable section

open CategoryTheory MonoidalCategory Finsupp TensorProduct
open scoped TensorProduct

namespace Canon.LusztigSpecialisation

universe u

variable {I : Type} [Fintype I] {D : CartanDatum I} {k : Type u} [Field k] [CharZero k] {ζ s : kˣ}
  {word : List I} (hD : D.IsFiniteType) (hword : D.IsLongestWord word)
  {X Y Z X' Y' : FinDimModule k (LusztigSpecialisation D ζ)}
  (hX : IsTypeOne D ζ X) (hY : IsTypeOne D ζ Y)

include hD hword

/-- The R-matrix is natural in both modules. -/
theorem rMatrixOperator_naturality (hX' : IsTypeOne D ζ X') (hY' : IsTypeOne D ζ Y')
    (f : X ⟶ X') (g : Y ⟶ Y') :
    rMatrixOperator word s hX' hY' ∘ₗ TensorProduct.map f.hom.hom.hom g.hom.hom.hom =
      TensorProduct.map f.hom.hom.hom g.hom.hom.hom ∘ₗ rMatrixOperator word s hX hY := by
  classical
  set F := TensorProduct.map f.hom.hom.hom g.hom.hom.hom
  have hC : ∀ c : (I → ℤ) → (I → ℤ) → k,
      weightScalar hX' hY' c ∘ₗ F = F ∘ₗ weightScalar hX hY c := fun c =>
    ext_weight_tmul hX hY fun μ x hx ν y hy => by
      simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul, weightScalar_tmul hX hY c hx hy,
        weightScalar_tmul hX' hY' c (hom_mem_weightSpace f hx) (hom_mem_weightSpace g hy), map_smul]
  have hP : ∀ z, pairAction D ζ X' Y' z ∘ₗ F = F ∘ₗ pairAction D ζ X Y z := fun z => by
    refine TensorProduct.ext' fun x y => ?_
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add z z' h h' =>
      simp only [map_add, LinearMap.add_comp, LinearMap.comp_add, LinearMap.add_apply, h, h']
    | tmul a b =>
      simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul, pairAction_tmul]
      exact congrArg₂ _ (FinDimModule.comm_apply f _ x).symm (FinDimModule.comm_apply g _ y).symm
  have hθ : seriesAction D ζ X' Y' (lusztigForm.formRSeries D word) ∘ₗ F =
      F ∘ₗ seriesAction D ζ X Y (lusztigForm.formRSeries D word) := by
    have hfin := finite_seriesCoeff_formRSeries (W := Y) hD hword hX
    have hfin' := finite_seriesCoeff_formRSeries (W := Y') hD hword hX'
    simp only [seriesAction]
    rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ hfin'.toFinset) fun n hn =>
        Finset.mem_coe.2 (Finset.mem_union_right _ (hfin'.mem_toFinset.2 hn)),
      finsum_eq_sum_of_support_subset _ (s := hfin.toFinset ∪ hfin'.toFinset) fun n hn =>
        Finset.mem_coe.2 (Finset.mem_union_left _ (hfin.mem_toFinset.2 hn))]
    refine LinearMap.ext fun t => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
    exact Finset.sum_congr rfl fun n _ => LinearMap.congr_fun (hP _) t
  simp only [rMatrixOperator, Module.End.mul_eq_comp, LinearMap.comp_assoc, hθ]
  rw [← LinearMap.comp_assoc, hC, LinearMap.comp_assoc]

variable (hs : s ^ D.weightDenominator = ζ)

include hs

/-- The hexagon in the second factor. -/
theorem rMatrixCommutor_tensor_right (hZ : IsTypeOne D ζ Z) (t : X ⊗[k] (Y ⊗[k] Z)) :
    TensorProduct.assoc k Y Z X (rMatrixCommutor (Y := (Y ⊗ Z : FinDimModule k _)) word s hX
        (isTypeOne_tensor hY hZ) t) =
      (rMatrixCommutor word s hX hZ).lTensor Y (TensorProduct.assoc k Y X Z
        ((rMatrixCommutor word s hX hY).rTensor Z ((TensorProduct.assoc k X Y Z).symm t))) := by
  change TensorProduct.assoc k Y Z X (TensorProduct.comm k X (Y ⊗[k] Z)
    ((rMatrixOperator (W := (Y ⊗ Z : FinDimModule k _)) word s hX (isTypeOne_tensor hY hZ) :
      Module.End k (X ⊗[k] (Y ⊗[k] Z))) t)) = _
  rw [rMatrixOperator_tensor_right hD hs hX hY hZ hword, Module.End.mul_apply]
  change TensorProduct.assoc k Y Z X (TensorProduct.comm k X (Y ⊗[k] Z)
    (TensorProduct.leftComm k Y X Z ((rMatrixOperator word s hX hZ).lTensor Y
      ((TensorProduct.leftComm k Y X Z).symm (TensorProduct.assoc k X Y Z
        ((rMatrixOperator word s hX hY).rTensor Z
          ((TensorProduct.assoc k X Y Z).symm t))))))) = _
  simp only [rMatrixCommutor, LinearMap.rTensor_comp, LinearMap.lTensor_comp,
    LinearMap.comp_apply]
  generalize (rMatrixOperator word s hX hY).rTensor Z ((TensorProduct.assoc k X Y Z).symm t) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' h h' => simp only [map_add, h, h']
  | tmul v z =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' h h' => simp only [add_tmul, map_add, h, h']
    | tmul x y =>
      simp only [TensorProduct.assoc_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, LinearMap.lTensor_tmul, TensorProduct.leftComm_symm_tmul]
      generalize rMatrixOperator word s hX hZ (x ⊗ₜ z) = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' h h' => simp only [tmul_add, map_add, h, h']
      | tmul a c => simp

/-- The hexagon in the first factor. -/
theorem rMatrixCommutor_tensor_left (hZ : IsTypeOne D ζ Z) (t : (X ⊗[k] Y) ⊗[k] Z) :
    (TensorProduct.assoc k Z X Y).symm (rMatrixCommutor (X := (X ⊗ Y : FinDimModule k _)) word s
        (isTypeOne_tensor hX hY) hZ t) =
      (rMatrixCommutor word s hX hZ).rTensor Y ((TensorProduct.assoc k X Z Y).symm
        ((rMatrixCommutor word s hY hZ).lTensor X (TensorProduct.assoc k X Y Z t))) := by
  have h := LinearMap.congr_fun (rMatrixOperator_tensor_left hD hs hX hY hZ hword)
    (TensorProduct.assoc k X Y Z t)
  rw [LinearEquiv.conjAlgEquiv_apply_apply, LinearEquiv.symm_apply_apply,
    ← LinearEquiv.eq_symm_apply] at h
  change (TensorProduct.assoc k Z X Y).symm (TensorProduct.comm k (X ⊗[k] Y) Z
    (rMatrixOperator (V := (X ⊗ Y : FinDimModule k _)) word s (isTypeOne_tensor hX hY) hZ t)) = _
  rw [h, Module.End.mul_apply]
  change (TensorProduct.assoc k Z X Y).symm (TensorProduct.comm k (X ⊗[k] Y) Z
    ((TensorProduct.assoc k X Y Z).symm (TensorProduct.leftComm k Y X Z
      ((rMatrixOperator word s hX hZ).lTensor Y ((TensorProduct.leftComm k Y X Z).symm
        ((rMatrixOperator word s hY hZ).lTensor X (TensorProduct.assoc k X Y Z t))))))) = _
  simp only [rMatrixCommutor, LinearMap.rTensor_comp, LinearMap.lTensor_comp,
    LinearMap.comp_apply]
  generalize (rMatrixOperator word s hY hZ).lTensor X (TensorProduct.assoc k X Y Z t) = u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add u u' h h' => simp only [map_add, h, h']
  | tmul x v =>
    induction v using TensorProduct.induction_on with
    | zero => simp
    | add v v' h h' => simp only [tmul_add, map_add, h, h']
    | tmul y z =>
      simp only [TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, LinearMap.lTensor_tmul, TensorProduct.leftComm_symm_tmul]
      generalize rMatrixOperator word s hX hZ (x ⊗ₜ z) = w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' h h' => simp only [tmul_add, add_tmul, map_add, h, h']
      | tmul a c => simp

/-- The swap after the R-matrix as an isomorphism of modules. -/
def rMatrixModuleIso : X ⊗ Y ≅ Y ⊗ X :=
  FinDimModule.isoMk
    (LinearEquiv.toFGModuleCatIso (LinearEquiv.ofBijective (rMatrixCommutor word s hX hY)
      (bijective_rMatrixCommutor hX hY hD hword)))
    (rMatrixCommutor_comp_action hX hY hD hword hs)

variable (P : ObjectProperty (FinDimModule k (LusztigSpecialisation D ζ))) [P.IsMonoidal]
  (hP : ∀ X, P X → IsTypeOne D ζ X)

/-- A class of modules of type one closed under tensor products, braided by the R-matrix. -/
@[instance_reducible]
def rMatrixBraided : BraidedCategory P.FullSubcategory where
  braiding X Y := ObjectProperty.isoMk _
    (rMatrixModuleIso hD hword (hP _ X.property) (hP _ Y.property) hs)
  braiding_naturality_right X {Y Z} f := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <| LinearMap.ext fun t => by
      change TensorProduct.comm k X.obj Z.obj (rMatrixOperator word s (hP _ X.property)
          (hP _ Z.property) (f.hom.hom.hom.hom.lTensor X.obj t)) =
        f.hom.hom.hom.hom.rTensor X.obj (TensorProduct.comm k X.obj Y.obj
          (rMatrixOperator word s (hP _ X.property) (hP _ Y.property) t))
      have h := LinearMap.congr_fun (rMatrixOperator_naturality (s := s) hD hword
        (hP _ X.property) (hP _ Y.property) (hP _ X.property) (hP _ Z.property)
        (𝟙 X.obj) f.hom) t
      simp only [LinearMap.comp_apply] at h
      refine (congrArg (TensorProduct.comm k X.obj Z.obj) h).trans ?_
      generalize rMatrixOperator word s (hP _ X.property) (hP _ Y.property) t = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u u' h h' => simp only [map_add, h, h']
      | tmul x y => rfl
  braiding_naturality_left {X Y} f Z := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <| LinearMap.ext fun t => by
      change TensorProduct.comm k Y.obj Z.obj (rMatrixOperator word s (hP _ Y.property)
          (hP _ Z.property) (f.hom.hom.hom.hom.rTensor Z.obj t)) =
        f.hom.hom.hom.hom.lTensor Z.obj (TensorProduct.comm k X.obj Z.obj
          (rMatrixOperator word s (hP _ X.property) (hP _ Z.property) t))
      have h := LinearMap.congr_fun (rMatrixOperator_naturality (s := s) hD hword
        (hP _ X.property) (hP _ Z.property) (hP _ Y.property) (hP _ Z.property)
        f.hom (𝟙 Z.obj)) t
      simp only [LinearMap.comp_apply] at h
      refine (congrArg (TensorProduct.comm k Y.obj Z.obj) h).trans ?_
      generalize rMatrixOperator word s (hP _ X.property) (hP _ Z.property) t = u
      induction u using TensorProduct.induction_on with
      | zero => simp
      | add u u' h h' => simp only [map_add, h, h']
      | tmul x y => rfl
  hexagon_forward X Y Z := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <| LinearMap.ext fun t => by
      refine (rMatrixCommutor_tensor_right hD hword (hP _ X.property) (hP _ Y.property) hs
        (hP _ Z.property) (TensorProduct.assoc k X.obj Y.obj Z.obj t)).trans ?_
      rw [LinearEquiv.symm_apply_apply]
      rfl
  hexagon_reverse X Y Z := ObjectProperty.hom_ext _ <| FinDimModule.hom_ext <|
    FGModuleCat.hom_ext <| LinearMap.ext fun t => by
      refine (rMatrixCommutor_tensor_left hD hword (hP _ X.property) (hP _ Y.property) hs
        (hP _ Z.property) ((TensorProduct.assoc k X.obj Y.obj Z.obj).symm t)).trans ?_
      rw [LinearEquiv.apply_symm_apply]
      rfl

/-- Its braiding is that of the R-matrix. -/
theorem isRMatrixCommutor_rMatrixBraided :
    letI := rMatrixBraided hD hword hs P hP
    ∀ X Y : P.FullSubcategory,
      IsRMatrixCommutor D ζ s word X.obj Y.obj (subMap (β_ X Y).hom) :=
  fun X Y => isRMatrixCommutor_rMatrixCommutor (hP _ X.property) (hP _ Y.property) hD hword hs

end Canon.LusztigSpecialisation

end
