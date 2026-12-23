/-
Tests for finite-dimensional vector spaces as the unit of the Deligne tensor product.
-/
import Canon.Lemmas.Export.Category.DeligneVectUnit
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Published.TensorCategory.VectAction.Sanity
import Canon.Published.TensorCategory.VectProduct
import Canon.TensorCat.TC.Product
import Mathlib

/-!
# Tests for finite-dimensional vector spaces as the unit of the Deligne tensor product

* For a finite tensor category the two functors present the category as `Vect ⊠ C` and as `C ⊠ Vect`,
  and these presentations are the ones given by the unit constraints of the product.
* The first functor is the canonical action of finite-dimensional vector spaces.
* In the category of rational vector spaces, the product of a plane and a line is a plane.
-/

namespace Published.TensorCategory

namespace VectProductSanity

open CategoryTheory Limits MonoidalCategory Module TensorCat

universe w

theorem copowerTensor_unit {k : Type w} [Field k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (X Y : C) :
    (copowerTensor (𝟙_ (FGModuleCat.{w} k)) (𝟙_ _) X Y).hom ≫
        ((copowerUnit X).hom ⊗ₘ (copowerUnit Y).hom) =
      copowerMap (λ_ (𝟙_ (FGModuleCat.{w} k))).hom (𝟙 (X ⊗ Y)) ≫ (copowerUnit (X ⊗ Y)).hom :=
  copower_hom_ext₂ fun (a b : k) => by
    have h : (λ_ (𝟙_ (FGModuleCat.{w} k))).hom.hom.hom (a ⊗ₜ[k] b) = a * b := rfl
    rw [copowerι_tensor_hom_assoc, tensorHom_comp_tensorHom, copowerι_unit_hom, copowerι_unit_hom,
      copowerι_map_assoc, Category.id_comp, h, copowerι_unit_hom, MonoidalCategory.tensorHom_def]
    simpa [mul_smul] using smul_comm b a (𝟙 (X ⊗ Y))

section Presentation

variable {k : Type w} [Field k] (C : FinTensorCat.{w, w, w + 1} k)

theorem hasFiniteBiproducts : HasFiniteBiproducts C.carrier :=
  IsLocallyFinite.hasFiniteBiproducts k C.carrier

attribute [local instance] hasFiniteBiproducts

/-- A finite tensor category `C` is the Deligne tensor product `Vect ⊠ C`. -/
theorem isDeligneTensorProduct_vectProduct :
    IsDeligneTensorProduct k (Functor.curry.obj (vectProduct k C.carrier).toFunctor) :=
  letI := IsLocallyFinite.toAbelian k C.carrier
  Export.isDeligneTensorProduct_of_bilinear_of_unit_iso
    (fun _ => ⟨⟨copowerMap_add_right _ _ _⟩, ⟨fun f r => copowerMap_smul_right r _ f⟩⟩)
    (fun _ => ⟨⟨copowerMap_add_left _ _ _⟩, ⟨fun a r => copowerMap_smul_left r a _⟩⟩)
    (NatIso.ofComponents copowerUnit copowerUnit_hom_naturality)

/-- The presentation of a finite tensor category `C` as `Vect ⊠ C`. -/
noncomputable def leftPresentation : FinTensorCat.Product (FinTensorCat.vect k) C C where
  functor := (vectProduct k C.carrier).toFunctor
  monoidal := (vectProduct k C.carrier).core.toMonoidal
  isDeligneTensorProduct := isDeligneTensorProduct_vectProduct C

/-- It is the presentation given by the left unit constraint of the Deligne tensor product. -/
theorem isLeftUnit : (leftPresentation C).IsLeftUnit :=
  ⟨fun X => copowerUnit X, copowerUnit_hom_naturality, fun X Y => by
    change (copowerTensor (𝟙_ (FGModuleCat.{w} k)) (𝟙_ _) X Y).inv ≫
      copowerMap (λ_ (𝟙_ (FGModuleCat.{w} k))).hom (𝟙 (X ⊗ Y)) ≫ (copowerUnit (X ⊗ Y)).hom = _
    exact (congrArg _ (copowerTensor_unit X Y).symm).trans (Iso.inv_hom_id_assoc _ _),
    Iso.inv_hom_id (copowerUnit (k := k) (𝟙_ C.carrier))⟩

/-- A finite tensor category `C` is the Deligne tensor product `C ⊠ Vect`. -/
theorem isDeligneTensorProduct_productVect :
    IsDeligneTensorProduct k (Functor.curry.obj (productVect k C.carrier).toFunctor) :=
  (isDeligneTensorProduct_vectProduct C).flip

/-- The presentation of a finite tensor category `C` as `C ⊠ Vect`. -/
noncomputable def rightPresentation : FinTensorCat.Product C (FinTensorCat.vect k) C where
  functor := (productVect k C.carrier).toFunctor
  monoidal := (productVect k C.carrier).core.toMonoidal
  isDeligneTensorProduct := isDeligneTensorProduct_productVect C

/-- It is the presentation given by the right unit constraint of the Deligne tensor product. -/
theorem isRightUnit : (rightPresentation C).IsRightUnit :=
  ⟨fun X => copowerUnit X, copowerUnit_hom_naturality, fun X Y => by
    change (copowerTensor (𝟙_ (FGModuleCat.{w} k)) (𝟙_ _) X Y).inv ≫
      copowerMap (λ_ (𝟙_ (FGModuleCat.{w} k))).hom (𝟙 (X ⊗ Y)) ≫ (copowerUnit (X ⊗ Y)).hom = _
    exact (congrArg _ (copowerTensor_unit X Y).symm).trans (Iso.inv_hom_id_assoc _ _),
    Iso.inv_hom_id (copowerUnit (k := k) (𝟙_ C.carrier))⟩

end Presentation

/-- The first functor is the canonical action of finite-dimensional vector spaces. -/
theorem vectProduct_obj {k : Type w} [Field k] {C : Type*} [Category* C] [Preadditive C]
    [Linear k C] [HasFiniteBiproducts C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalLinear k C] (V : FGModuleCat.{w} k) (X : C) :
    (vectProduct k C).obj (V, X) = (vectLeftAction k C).actionObj V X ∧
      (productVect k C).obj (X, V) = (vectRightAction k C).actionObj X V :=
  ⟨rfl, rfl⟩

attribute [local instance] Abelian.hasFiniteBiproducts

/-- In the category of rational vector spaces, the product of a plane and a line is a plane. -/
theorem finrank_vectProduct :
    finrank ℚ ((vectProduct ℚ (FGModuleCat.{0} ℚ)).obj
      (FGModuleCat.of ℚ (Fin 2 → ℚ), FGModuleCat.of ℚ ℚ)) = 2 :=
  VectActionSanity.finrank_left

/-- In the category of rational vector spaces, the product of a line and a plane is a plane. -/
theorem finrank_productVect :
    finrank ℚ ((productVect ℚ (FGModuleCat.{0} ℚ)).obj
      (FGModuleCat.of ℚ ℚ, FGModuleCat.of ℚ (Fin 2 → ℚ))) = 2 :=
  VectActionSanity.finrank_left

end VectProductSanity

end Published.TensorCategory
