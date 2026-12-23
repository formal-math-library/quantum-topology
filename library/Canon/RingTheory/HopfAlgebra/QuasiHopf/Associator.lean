import Canon.RingTheory.HopfAlgebra.QuasiHopf
import Mathlib.Algebra.Lie.Free

noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (map)
open CategoryTheory MonoidalCategory

universe w v u v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory.QuasiFiberFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (F : QuasiFiberFunctor k C)

def IsNormalized : Prop :=
  (∀ X : C, F.tensorIso.hom.app (𝟙_ C, X) =
    F.unitIso.hom ▷ F.toFunctor.obj X ≫ (λ_ _).hom ≫ F.toFunctor.map (λ_ X).inv) ∧
  ∀ X : C, F.tensorIso.hom.app (X, 𝟙_ C) =
    F.toFunctor.obj X ◁ F.unitIso.hom ≫ (ρ_ _).hom ≫ F.toFunctor.map (ρ_ X).inv

def twistBy (T : F.toFunctor.prod F.toFunctor ⋙ tensor (FGModuleCat.{w} k) ≅
    F.toFunctor.prod F.toFunctor ⋙ tensor (FGModuleCat.{w} k)) : QuasiFiberFunctor k C :=
  { F with tensorIso := T ≪≫ F.tensorIso }

def TwistEquivalent (F₁ F₂ : QuasiFiberFunctor k C) : Prop :=
  ∃ T, F₂ = F₁.twistBy T

def associator : F.toFunctor.prod (F.toFunctor.prod F.toFunctor ⋙ tensor _) ⋙
      tensor (FGModuleCat.{w} k) ≅
    F.toFunctor.prod (F.toFunctor.prod F.toFunctor ⋙ tensor _) ⋙ tensor (FGModuleCat.{w} k) :=
  NatIso.ofComponents (fun XYZ => (α_ _ _ _).symm ≪≫
      whiskerRightIso (F.tensorIso.app (XYZ.1, XYZ.2.1)) _ ≪≫
      F.tensorIso.app (XYZ.1 ⊗ XYZ.2.1, XYZ.2.2) ≪≫ F.toFunctor.mapIso (α_ _ _ _) ≪≫
      (F.tensorIso.app (XYZ.1, XYZ.2.1 ⊗ XYZ.2.2)).symm ≪≫
      whiskerLeftIso _ (F.tensorIso.app (XYZ.2.1, XYZ.2.2)).symm) (by
    rintro ⟨X, Y, Z⟩ ⟨X', Y', Z'⟩ ⟨f, g, h⟩
    have h1 := F.tensorIso.hom.naturality ((f, g) : (X, Y) ⟶ (X', Y'))
    have h2 := F.tensorIso.hom.naturality ((f ⊗ₘ g, h) : (X ⊗ Y, Z) ⟶ (X' ⊗ Y', Z'))
    have h3 := F.tensorIso.inv.naturality ((f, g ⊗ₘ h) : (X, Y ⊗ Z) ⟶ (X', Y' ⊗ Z'))
    have h4 := F.tensorIso.inv.naturality ((g, h) : (Y, Z) ⟶ (Y', Z'))
    simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Functor.comp_map,
      Functor.prod_map, tensor_map] at h1 h2 h3 h4
    simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Functor.comp_map,
      Functor.prod_map, tensor_map, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Iso.app_hom, Functor.mapIso_hom, Iso.app_inv, whiskerLeftIso_hom, Category.assoc,
      associator_inv_naturality_assoc]
    rw [tensorHom_comp_whiskerRight_assoc, h1, ← whiskerRight_comp_tensorHom_assoc,
      reassoc_of% h2, ← F.toFunctor.map_comp_assoc, associator_naturality,
      F.toFunctor.map_comp_assoc, reassoc_of% h3, tensorHom_comp_whiskerLeft, h4,
      ← whiskerLeft_comp_tensorHom])

end CategoryTheory.QuasiFiberFunctor

namespace CategoryTheory.Functor

variable {k : Type w} [CommSemiring k] {C : Type u₁} [Category.{v₁} C] {C' : Type u₂}
  [Category.{v₂} C'] {D : Type u₃} [Category.{v₃} D] [Preadditive D] [CategoryTheory.Linear k D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear k D] (G : C ⥤ D) (H : C' ⥤ D)

def endTensorLeft : End G →ₐ[k] End (G.prod H ⋙ tensor D) where
  toFun a :=
    { app := fun XY => a.app XY.1 ▷ H.obj XY.2
      naturality := by
        rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
        dsimp only [comp_obj, prod_obj, tensor_obj, comp_map, prod_map, tensor_map]
        rw [tensorHom_def', Category.assoc, ← comp_whiskerRight, a.naturality, comp_whiskerRight,
          whisker_exchange_assoc] }
  map_one' := NatTrans.ext <| funext fun XY => id_whiskerRight _ _
  map_mul' a b := NatTrans.ext <| funext fun XY => comp_whiskerRight _ _ _
  map_zero' := NatTrans.ext <| funext fun XY => MonoidalPreadditive.zero_whiskerRight
  map_add' a b := NatTrans.ext <| funext fun XY => MonoidalPreadditive.add_whiskerRight _ _
  commutes' r := NatTrans.ext <| funext fun XY => by
    change (r • 𝟙 G).app XY.1 ▷ H.obj XY.2 = (r • 𝟙 (G.prod H ⋙ tensor D)).app XY
    simp only [NatTrans.app_smul, NatTrans.id_app, MonoidalLinear.smul_whiskerRight,
      id_whiskerRight, comp_obj, prod_obj, tensor_obj]

def endTensorRight : End H →ₐ[k] End (G.prod H ⋙ tensor D) where
  toFun b :=
    { app := fun XY => G.obj XY.1 ◁ b.app XY.2
      naturality := by
        rintro ⟨X, Y⟩ ⟨X', Y'⟩ ⟨f, g⟩
        dsimp only [comp_obj, prod_obj, tensor_obj, comp_map, prod_map, tensor_map]
        rw [tensorHom_def', Category.assoc, ← whisker_exchange,
          ← MonoidalCategory.whiskerLeft_comp_assoc, b.naturality,
          MonoidalCategory.whiskerLeft_comp_assoc] }
  map_one' := NatTrans.ext <| funext fun XY => MonoidalCategory.whiskerLeft_id _ _
  map_mul' a b := NatTrans.ext <| funext fun XY => MonoidalCategory.whiskerLeft_comp _ _ _
  map_zero' := NatTrans.ext <| funext fun XY => MonoidalPreadditive.whiskerLeft_zero
  map_add' a b := NatTrans.ext <| funext fun XY => MonoidalPreadditive.whiskerLeft_add _ _
  commutes' r := NatTrans.ext <| funext fun XY => by
    change G.obj XY.1 ◁ (r • 𝟙 H).app XY.2 = (r • 𝟙 (G.prod H ⋙ tensor D)).app XY
    simp only [NatTrans.app_smul, NatTrans.id_app, MonoidalLinear.whiskerLeft_smul,
      MonoidalCategory.whiskerLeft_id, comp_obj, prod_obj, tensor_obj]

def endTensorEnd : End G ⊗[k] End H →ₐ[k] End (G.prod H ⋙ tensor D) :=
  Algebra.TensorProduct.lift (endTensorLeft G H) (endTensorRight G H) fun a b =>
    show Commute (endTensorLeft G H a) (endTensorRight G H b) from
      NatTrans.ext <| funext fun XY => whisker_exchange (a.app XY.1) (b.app XY.2)

end CategoryTheory.Functor

namespace CategoryTheory.QuasiFiberFunctor

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (F : QuasiFiberFunctor k C)

def endComul :
    End F.toFunctor →ₐ[k] End (F.toFunctor.prod F.toFunctor ⋙ tensor (FGModuleCat.{w} k)) where
  toFun a := F.tensorIso.hom ≫ Functor.whiskerLeft (tensor C) a ≫ F.tensorIso.inv
  map_one' := NatTrans.ext <| funext fun XY => by
    change _ ≫ 𝟙 _ ≫ _ = 𝟙 _
    simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Category.id_comp,
      Iso.hom_inv_id_app]
  map_mul' a b := NatTrans.ext <| funext fun XY => by
    change _ ≫ (b.app _ ≫ a.app _) ≫ _ = (_ ≫ b.app _ ≫ _) ≫ (_ ≫ a.app _ ≫ _)
    simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Category.assoc,
      Iso.inv_hom_id_app_assoc]
  map_zero' := NatTrans.ext <| funext fun XY => by
    change _ ≫ 0 ≫ _ = 0
    simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Limits.zero_comp,
      Limits.comp_zero]
  map_add' a b := NatTrans.ext <| funext fun XY => by
    change _ ≫ (a.app _ + b.app _) ≫ _ = (_ ≫ a.app _ ≫ _) + (_ ≫ b.app _ ≫ _)
    simp only [Functor.comp_obj, Functor.prod_obj, tensor_obj, Preadditive.add_comp,
      Preadditive.comp_add]
  commutes' r := NatTrans.ext <| funext fun XY => by
    change _ ≫ (r • 𝟙 F.toFunctor).app _ ≫ _ = (r • 𝟙 _ : End (F.toFunctor.prod F.toFunctor ⋙
      tensor (FGModuleCat.{w} k))).app XY
    simp only [NatTrans.app_smul, NatTrans.id_app, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.hom_inv_id_app]
    exact (NatTrans.app_smul XY r (𝟙 _)).symm

def endCounit : End F.toFunctor →ₐ[k] k where
  toFun a := (F.unitIso.inv ≫ a.app (𝟙_ C) ≫ F.unitIso.hom).hom.hom (1 : k)
  map_one' := by
    change (F.unitIso.inv ≫ 𝟙 _ ≫ F.unitIso.hom).hom.hom (1 : k) = 1
    simp only [ObjectProperty.tensorUnit_obj, Category.id_comp, Iso.inv_hom_id,
      ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id, LinearMap.id_coe, id_eq]
  map_mul' a b := by
    have e : F.unitIso.inv ≫ (b.app (𝟙_ C) ≫ a.app (𝟙_ C)) ≫ F.unitIso.hom =
        (F.unitIso.inv ≫ b.app (𝟙_ C) ≫ F.unitIso.hom) ≫
          (F.unitIso.inv ≫ a.app (𝟙_ C) ≫ F.unitIso.hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    change (F.unitIso.inv ≫ (b.app _ ≫ a.app _) ≫ F.unitIso.hom).hom.hom (1 : k) =
      (F.unitIso.inv ≫ a.app (𝟙_ C) ≫ F.unitIso.hom).hom.hom (1 : k) *
        (F.unitIso.inv ≫ b.app (𝟙_ C) ≫ F.unitIso.hom).hom.hom (1 : k)
    rw [e]
    generalize F.unitIso.inv ≫ b.app (𝟙_ C) ≫ F.unitIso.hom = φ
    generalize F.unitIso.inv ≫ a.app (𝟙_ C) ≫ F.unitIso.hom = ψ
    change ψ.hom.hom (φ.hom.hom (1 : k)) = ψ.hom.hom (1 : k) * φ.hom.hom (1 : k)
    have h := ψ.hom.hom.map_smul (φ.hom.hom (1 : k)) (1 : k)
    simp only [smul_eq_mul, mul_one] at h
    rw [h, mul_comm]
  map_zero' := by
    change (F.unitIso.inv ≫ 0 ≫ F.unitIso.hom).hom.hom (1 : k) = 0
    simp only [ObjectProperty.tensorUnit_obj, Limits.zero_comp, Limits.comp_zero,
      ObjectProperty.zero_hom, ModuleCat.hom_zero, LinearMap.zero_apply]
  map_add' a b := by
    change (F.unitIso.inv ≫ (a.app _ + b.app _) ≫ F.unitIso.hom).hom.hom (1 : k) = _
    simp only [Preadditive.add_comp, Preadditive.comp_add]
    rfl
  commutes' r := by
    change (F.unitIso.inv ≫ (r • 𝟙 F.toFunctor).app _ ≫ F.unitIso.hom).hom.hom (1 : k) = r
    simp only [NatTrans.app_smul, NatTrans.id_app, Linear.smul_comp, Linear.comp_smul,
      Category.id_comp, Iso.inv_hom_id]
    change r • (1 : k) = r
    exact mul_one r

def endTensorComparison₂ : End F.toFunctor ⊗[k] End F.toFunctor →ₐ[k]
    End (F.toFunctor.prod F.toFunctor ⋙ tensor (FGModuleCat.{w} k)) :=
  F.toFunctor.endTensorEnd F.toFunctor

def endTensorComparison₃ : End F.toFunctor ⊗[k] (End F.toFunctor ⊗[k] End F.toFunctor) →ₐ[k]
    End (F.toFunctor.prod (F.toFunctor.prod F.toFunctor ⋙ tensor _) ⋙
      tensor (FGModuleCat.{w} k)) :=
  (F.toFunctor.endTensorEnd (F.toFunctor.prod F.toFunctor ⋙ tensor _)).comp
    (map (.id k _) F.endTensorComparison₂)

def endAssoc (h : Function.Bijective F.endTensorComparison₃) :
    (End F.toFunctor ⊗[k] (End F.toFunctor ⊗[k] End F.toFunctor))ˣ :=
  Units.map (AlgEquiv.ofBijective _ h).symm.toAlgHom.toRingHom.toMonoidHom
    ((Aut.unitsEndEquivAut _).symm F.associator)

def endQuasiBialgebraStruct (h₂ : Function.Bijective F.endTensorComparison₂)
    (h₃ : Function.Bijective F.endTensorComparison₃) :
    QuasiBialgebraStruct k (End F.toFunctor) where
  comul := (AlgEquiv.ofBijective _ h₂).symm.toAlgHom.comp F.endComul
  counit := F.endCounit
  assoc := F.endAssoc h₃

end CategoryTheory.QuasiFiberFunctor

open FreeLieAlgebra in
def barNatanLogAssociator : FreeLieAlgebra ℚ (Fin 2) :=
  let L : FreeLieAlgebra ℚ (Fin 2) → FreeLieAlgebra ℚ (Fin 2) → FreeLieAlgebra ℚ (Fin 2) :=
    fun a b => (1 / 48 : ℚ) • ⁅a, b⁆ - (1 / 1440 : ℚ) • ⁅a, ⁅a, ⁅a, b⁆⁆⁆ -
      (1 / 11520 : ℚ) • ⁅a, ⁅b, ⁅a, b⁆⁆⁆ + (1 / 60480 : ℚ) • ⁅a, ⁅a, ⁅a, ⁅a, ⁅a, b⁆⁆⁆⁆⁆ +
      (1 / 1451520 : ℚ) • ⁅a, ⁅a, ⁅a, ⁅b, ⁅a, b⁆⁆⁆⁆⁆ +
      (13 / 1161216 : ℚ) • ⁅a, ⁅a, ⁅b, ⁅b, ⁅a, b⁆⁆⁆⁆⁆ +
      (17 / 1451520 : ℚ) • ⁅a, ⁅b, ⁅a, ⁅a, ⁅a, b⁆⁆⁆⁆⁆ +
      (1 / 1451520 : ℚ) • ⁅a, ⁅b, ⁅a, ⁅b, ⁅a, b⁆⁆⁆⁆⁆
  L (of ℚ 0) (of ℚ 1) - L (of ℚ 1) (of ℚ 0)

namespace QuasiBialgebraStruct

variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H] (Q : QuasiBialgebraStruct k H)

def IsQuasiHopfSubalgebra (S : H →ₐ[k] Hᵐᵒᵖ) (α β : H) (K : Subalgebra k H) : Prop :=
  (∀ x ∈ K, Q.comul x ∈ (map K.val K.val).range) ∧ (∀ x ∈ K, MulOpposite.unop (S x) ∈ K) ∧
    Q.assoc.val ∈ (map K.val (map K.val K.val)).range ∧
    Q.assoc⁻¹.val ∈ (map K.val (map K.val K.val)).range ∧ α ∈ K ∧ β ∈ K

end QuasiBialgebraStruct
