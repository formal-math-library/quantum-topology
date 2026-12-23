import Canon.RingTheory.HopfAlgebra.Representation
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Transport


universe u v
open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace HopfAlgebra.FDRep

section Algebra
variable {k : Type u} {U : Type v} [Field k] [Ring U] [Algebra k U]

def intertwiners (X Y : FDRep k U) : Submodule k (X →ₗ[k] Y) where
  carrier := {f | ∀ a, f ∘ₗ X.ρ a = Y.ρ a ∘ₗ f}
  add_mem' {f g} hf hg a := by rw [LinearMap.add_comp, LinearMap.comp_add, hf a, hg a]
  zero_mem' a := by rw [LinearMap.zero_comp, LinearMap.comp_zero]
  smul_mem' c f hf a := by rw [LinearMap.smul_comp, LinearMap.comp_smul, hf a]

instance : Preadditive (FDRep k U) where
  homGroup X Y := Equiv.addCommGroup (β := intertwiners X Y)
    ⟨fun f => ⟨f.toLinearMap, f.comm⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩
  add_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_add _ _ _)
  comp_add _ _ _ _ _ _ := Hom.ext (LinearMap.add_comp _ _ _)

instance : Linear k (FDRep k U) where
  homModule X Y := Equiv.module k (α := X ⟶ Y) (β := intertwiners X Y)
    ⟨fun f => ⟨f.toLinearMap, f.comm⟩, fun f => ⟨f.1, f.2⟩, fun _ => rfl, fun _ => rfl⟩
  smul_comp _ _ _ _ _ _ := Hom.ext (LinearMap.comp_smul _ _ _)
  comp_smul _ _ _ _ _ _ := Hom.ext (LinearMap.smul_comp _ _ _)

noncomputable def act (X Y : FDRep k U) : U ⊗[k] U →ₐ[k] Module.End k (X ⊗[k] Y) :=
  (Module.endTensorEndAlgHom (S := k)).comp (Algebra.TensorProduct.map X.ρ Y.ρ)

noncomputable def act₃ (X Y Z : FDRep k U) : U ⊗[k] U ⊗[k] U →ₐ[k] Module.End k (X ⊗[k] Y ⊗[k] Z) :=
  (Module.endTensorEndAlgHom (S := k)).comp (Algebra.TensorProduct.map (act X Y) Z.ρ)

def isoMk {X Y : FDRep k U} (e : X ≃ₗ[k] Y)
    (h : ∀ a, e.toLinearMap ∘ₗ X.ρ a = Y.ρ a ∘ₗ e.toLinearMap) : X ≅ Y where
  hom := ⟨e.toLinearMap, h⟩
  inv := ⟨e.symm.toLinearMap, fun a => by rw [LinearEquiv.toLinearMap_symm_comp_eq,
    ← LinearMap.comp_assoc, LinearEquiv.eq_comp_toLinearMap_symm, h]⟩
  hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply)

variable (k U) in
@[simps] def forget : FDRep k U ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k X
  map f := ModuleCat.ofHom f.toLinearMap

instance : (forget k U).Faithful := ⟨fun h => Hom.ext (congrArg ModuleCat.Hom.hom h)⟩

end Algebra
section Bialgebra
variable {k : Type u} {U : Type v} [Field k] [Ring U] [Bialgebra k U]

open Coalgebra in
open Module (endTensorEndAlgHom endTensorEndAlgHom_apply) in
open Algebra.TensorProduct (map) in
noncomputable instance : MonoidalCategoryStruct (FDRep k U) where
  tensorObj := tensor
  whiskerLeft X _ _ g := tensorHom (𝟙 X) g
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom := tensorHom
  tensorUnit := trivial k
  associator X Y Z := isoMk (X := (X.tensor Y).tensor Z) (Y := X.tensor (Y.tensor Z))
      (TensorProduct.assoc k X Y Z) fun a => by
    let e := (TensorProduct.assoc k X Y Z).toLinearMap
    let A₂ (X Y : FDRep k U) := (endTensorEndAlgHom (S := k)).comp (map X.ρ Y.ρ)
    let Φ := (endTensorEndAlgHom (S := k)).comp (map X.ρ (A₂ Y Z))
    have key (s : U ⊗[k] U) (c : U) : e ∘ₗ endTensorEndAlgHom (S := k) (A₂ X Y s ⊗ₜ Z.ρ c) =
        Φ (TensorProduct.assoc k U U U (s ⊗ₜ c)) ∘ₗ e := by
      induction s using TensorProduct.induction_on with
      | zero => simp only [map_zero, TensorProduct.zero_tmul, LinearMap.comp_zero,
          LinearMap.zero_comp]
      | add s t hs ht => simp only [map_add, TensorProduct.add_tmul, LinearMap.comp_add,
          LinearMap.add_comp, hs, ht]
      | tmul b b' => exact TensorProduct.ext_threefold fun x y z => rfl
    have hL (t : U ⊗[k] U) : e ∘ₗ endTensorEndAlgHom (S := k)
        (map ((A₂ X Y).comp (Bialgebra.comulAlgHom k U)) Z.ρ t) =
        Φ (TensorProduct.assoc k U U U (comul.rTensor U t)) ∘ₗ e := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
      | tmul b c => exact key (comul b) c
    have hR (t : U ⊗[k] U) : endTensorEndAlgHom (S := k)
        (map X.ρ ((A₂ Y Z).comp (Bialgebra.comulAlgHom k U)) t) =
        Φ (comul.lTensor U t) := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero]
      | add s t hs ht => simp only [map_add, hs, ht]
      | tmul b c => rfl
    have := hL (comul a); rw [coassoc_apply, ← hR] at this; exact this
  leftUnitor X := isoMk (X := (trivial k).tensor X) (Y := X) (TensorProduct.lid k X) fun a => by
    have key (t : U ⊗[k] U) : (TensorProduct.lid k X).toLinearMap ∘ₗ endTensorEndAlgHom (S := k)
        (map ((Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k U)) X.ρ t) = X.ρ
        (TensorProduct.lid k U (counit.rTensor U t)) ∘ₗ (TensorProduct.lid k X).toLinearMap := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
      | tmul b c =>
        refine TensorProduct.ext' fun c' x => ?_
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
          Bialgebra.counitAlgHom_apply, Algebra.ofId_apply, endTensorEndAlgHom_apply,
          LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul,
          Module.algebraMap_end_apply, smul_eq_mul, TensorProduct.lid_tmul,
          LinearMap.rTensor_tmul, map_smul, LinearMap.coe_smul, Pi.smul_apply, smul_smul]
    have := key (comul a); rwa [rTensor_counit_comul, TensorProduct.lid_tmul, one_smul] at this
  rightUnitor X := isoMk (X := X.tensor (trivial k)) (Y := X) (TensorProduct.rid k X) fun a => by
    have key (t : U ⊗[k] U) : (TensorProduct.rid k X).toLinearMap ∘ₗ endTensorEndAlgHom (S := k)
        (map X.ρ ((Algebra.ofId k (Module.End k k)).comp (Bialgebra.counitAlgHom k U)) t) = X.ρ
        (TensorProduct.rid k U (counit.lTensor U t)) ∘ₗ (TensorProduct.rid k X).toLinearMap := by
      induction t using TensorProduct.induction_on with
      | zero => simp only [map_zero, LinearMap.comp_zero, LinearMap.zero_comp]
      | add s t hs ht => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hs, ht]
      | tmul b c =>
        refine TensorProduct.ext' fun x c' => ?_
        simp only [Algebra.TensorProduct.map_tmul, AlgHom.coe_comp, Function.comp_apply,
          Bialgebra.counitAlgHom_apply, Algebra.ofId_apply, endTensorEndAlgHom_apply,
          LinearMap.coe_comp, LinearEquiv.coe_coe, TensorProduct.AlgebraTensorModule.map_tmul,
          Module.algebraMap_end_apply, smul_eq_mul, TensorProduct.rid_tmul,
          LinearMap.lTensor_tmul, map_smul, LinearMap.coe_smul, Pi.smul_apply, smul_smul]
    have := key (comul a); rwa [lTensor_counit_comul, TensorProduct.rid_tmul, one_smul] at this

noncomputable instance : MonoidalCategory (FDRep k U) :=
  Monoidal.induced (forget k U)
    { μIso _ _ := Iso.refl _
      whiskerLeft_eq _ _ _ _ := by ext; rfl
      whiskerRight_eq _ _ := by ext; rfl
      tensorHom_eq _ _ := by ext; rfl
      εIso := Iso.refl _
      associator_eq _ _ _ := ModuleCat.hom_ext <| TensorProduct.ext_threefold fun _ _ _ => rfl
      leftUnitor_eq _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl
      rightUnitor_eq _ := ModuleCat.hom_ext <| TensorProduct.ext' fun _ _ => rfl }

instance : MonoidalPreadditive (FDRep k U) where
  whiskerLeft_zero := Hom.ext (TensorProduct.map_zero_right _)
  zero_whiskerRight := Hom.ext (TensorProduct.map_zero_left _)
  whiskerLeft_add _ _ := Hom.ext (TensorProduct.map_add_right _ _ _)
  add_whiskerRight _ _ := Hom.ext (TensorProduct.map_add_left _ _ _)

instance : MonoidalLinear k (FDRep k U) where
  whiskerLeft_smul _ _ _ c _ := Hom.ext (TensorProduct.map_smul_right c _ _)
  smul_whiskerRight c _ _ _ _ := Hom.ext (TensorProduct.map_smul_left c _ _)

@[simp] theorem tensorObj_eq (X Y : FDRep k U) : X ⊗ Y = X.tensor Y := rfl
@[simp] theorem tensorUnit_eq : 𝟙_ (FDRep k U) = trivial k := rfl
@[simp] theorem tensorHom_eq {X X' Y Y' : FDRep k U} (f : X ⟶ X') (g : Y ⟶ Y') :
    f ⊗ₘ g = tensorHom f g := rfl
@[simp] theorem associator_hom_tmul (X Y Z : FDRep k U) (x : X) (y : Y) (z : Z) :
    (α_ X Y Z).hom.toLinearMap ((x ⊗ₜ[k] y) ⊗ₜ[k] z) = x ⊗ₜ[k] (y ⊗ₜ[k] z) := rfl

end Bialgebra
end HopfAlgebra.FDRep
