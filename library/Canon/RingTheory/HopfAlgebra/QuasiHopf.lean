import Canon.RingTheory.HopfAlgebra.Reconstruction


noncomputable section

open scoped TensorProduct
open Algebra.TensorProduct (map includeLeft includeRight)
open CategoryTheory MonoidalCategory

/-- The data `(Δ, ε, Φ)` of a quasi-bialgebra on a `k`-algebra `H`: the comultiplication
`Δ : H → H ⊗ H` and the counit `ε : H → k`, homomorphisms of `k`-algebras with unit, and the
associator `Φ`, an invertible element of `H ⊗ H ⊗ H`, bracketed as `H ⊗ (H ⊗ H)`. The four
conditions on these data are `QuasiBialgebraStruct.IsQuasiBialgebra`.

See more: egno-tensor-categories p.128 -/
structure QuasiBialgebraStruct (k H : Type*) [CommSemiring k] [Semiring H] [Algebra k H] where
  comul : H →ₐ[k] H ⊗[k] H
  counit : H →ₐ[k] k
  assoc : (H ⊗[k] (H ⊗[k] H))ˣ

def Bialgebra.toQuasiBialgebraStruct (k H : Type*) [CommSemiring k] [Semiring H] [Bialgebra k H] :
    QuasiBialgebraStruct k H where
  comul := Bialgebra.comulAlgHom k H
  counit := Bialgebra.counitAlgHom k H
  assoc := 1

namespace QuasiBialgebraStruct

variable {k H : Type*} [CommSemiring k] [Semiring H] [Algebra k H] (Q : QuasiBialgebraStruct k H)

/-- The four conditions making `(H, Δ, ε, Φ)` a quasi-bialgebra: quasi-coassociativity
`(id ⊗ Δ)(Δ(h)) = Φ · (Δ ⊗ id)(Δ(h)) · Φ⁻¹`, the pentagon
`(id ⊗ id ⊗ Δ)(Φ) · (Δ ⊗ id ⊗ id)(Φ) = (1 ⊗ Φ) · (id ⊗ Δ ⊗ id)(Φ) · (Φ ⊗ 1)`, the two counit
identities, and the normalisation `(id ⊗ ε ⊗ id)(Φ) = 1 ⊗ 1`. Tensor powers are bracketed to the
right, and `Algebra.TensorProduct.assoc` moves the brackets.

See more: egno-tensor-categories p.128 -/
structure IsQuasiBialgebra : Prop where
  comul_comul (h : H) : map (.id k H) Q.comul (Q.comul h) =
    Q.assoc.val * Algebra.TensorProduct.assoc k k k H H H (map Q.comul (.id k H) (Q.comul h)) *
      Q.assoc⁻¹.val
  pentagon : map (.id k H) (map (.id k H) Q.comul) Q.assoc.val *
      Algebra.TensorProduct.assoc k k k H H (H ⊗[k] H)
        (map Q.comul (.id k (H ⊗[k] H)) Q.assoc.val) =
    ((1 : H) ⊗ₜ[k] Q.assoc.val) *
      map (.id k H) (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
        (map (.id k H) (map Q.comul (.id k H)) Q.assoc.val) *
      map (.id k H) (Algebra.TensorProduct.assoc k k k H H H).toAlgHom
        (Algebra.TensorProduct.assoc k k k H (H ⊗[k] H) H (Q.assoc.val ⊗ₜ[k] (1 : H)))
  counit_left (h : H) : Algebra.TensorProduct.lid k H (map Q.counit (.id k H) (Q.comul h)) = h
  counit_right (h : H) : Algebra.TensorProduct.rid k k H (map (.id k H) Q.counit (Q.comul h)) = h
  assoc_counit : map (.id k H) ((Algebra.TensorProduct.lid k H).toAlgHom.comp
    (map Q.counit (.id k H))) Q.assoc.val = 1

/-- A homomorphism of quasi-bialgebras `(H, Δ, ε, Φ) → (H', Δ', ε', Φ')`: a homomorphism `f` of
`k`-algebras with unit such that `Δ' ∘ f = (f ⊗ f) ∘ Δ`, `ε' ∘ f = ε` and `(f ⊗ f ⊗ f)(Φ) = Φ'`.

See more: egno-tensor-categories p.128 -/
structure Hom {H' : Type*} [Semiring H'] [Algebra k H'] (Q' : QuasiBialgebraStruct k H') extends
    H →ₐ[k] H' where
  map_comul (x : H) : Q'.comul (toAlgHom x) = map toAlgHom toAlgHom (Q.comul x)
  map_counit (x : H) : Q'.counit (toAlgHom x) = Q.counit x
  map_assoc : map toAlgHom (map toAlgHom toAlgHom) Q.assoc.val = Q'.assoc.val

def antipodeLeftMap (S : H →ₐ[k] Hᵐᵒᵖ) (α : H) : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k α ∘ₗ
    (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap) LinearMap.id

def antipodeRightMap (S : H →ₐ[k] Hᵐᵒᵖ) (β : H) : H ⊗[k] H →ₗ[k] H :=
  LinearMap.mul' k H ∘ₗ TensorProduct.map (LinearMap.mulRight k β)
    ((MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap)

structure IsAntipode (S : H →ₐ[k] Hᵐᵒᵖ) (α β : H) : Prop where
  left (a : H) : antipodeLeftMap S α (Q.comul a) = Q.counit a • α
  right (a : H) : antipodeRightMap S β (Q.comul a) = Q.counit a • β
  assoc_left : LinearMap.mul' k H
    (TensorProduct.map (LinearMap.mulRight k β) (antipodeLeftMap S α) Q.assoc.val) = 1
  assoc_right : LinearMap.mul' k H (TensorProduct.map (LinearMap.mulRight k α ∘ₗ
    (MulOpposite.opLinearEquiv k).symm.toLinearMap ∘ₗ S.toLinearMap) (antipodeRightMap S β)
      Q.assoc⁻¹.val) = 1

def IsQuasiHopf : Prop :=
  Q.IsQuasiBialgebra ∧ ∃ (S : H →ₐ[k] Hᵐᵒᵖ) (α β : H), Q.IsAntipode S α β ∧ Function.Bijective S

end QuasiBialgebraStruct

namespace Bialgebra

variable {k H : Type*} [CommSemiring k] [Semiring H] [Bialgebra k H]

def IsGaugeTransformation (v : Hˣ) (J₁ J₂ : (H ⊗[k] H)ˣ) : Prop :=
  (J₂ : H ⊗[k] H) = comulAlgHom k H v.val * J₁.val * ((↑v⁻¹ : H) ⊗ₜ[k] (↑v⁻¹ : H))

def GaugeEquivalent (J₁ J₂ : (H ⊗[k] H)ˣ) : Prop := ∃ v : Hˣ, IsGaugeTransformation v J₁ J₂

end Bialgebra

namespace CategoryTheory.Functor

variable {k C : Type*} [CommRing k] [Category C] [MonoidalCategory C] [RightRigidCategory C]
  (F : C ⥤ ModuleCat k) (J : F.prod F ⋙ tensor (ModuleCat k) ≅ tensor C ⋙ F)
  (e : F.obj (𝟙_ C) ≅ 𝟙_ (ModuleCat k))
  (ξ : ∀ X : C, F.obj X ≃ₗ[k] Module.Dual k (F.obj Xᘁ))

def quasiFiberAlphaApp (X : C) : F.obj X →ₗ[k] F.obj X :=
  (ξ X).symm.toLinearMap ∘ₗ
    (TensorProduct.curry (J.hom.app (Xᘁ, X) ≫ F.map (ε_ X Xᘁ) ≫ e.hom).hom).flip

def quasiFiberBetaApp (X : C) : F.obj X →ₗ[k] F.obj X :=
  (TensorProduct.rid k (F.obj X)).toLinearMap ∘ₗ
    LinearMap.applyₗ ((e.inv ≫ F.map (η_ X Xᘁ) ≫ J.inv.app (X, Xᘁ)).hom (1 : k)) ∘ₗ
    LinearMap.lTensorHom (M := F.obj X) ∘ₗ (ξ X).toLinearMap

def quasiFiberAntipodeApp (a : End F) (X : C) : F.obj X →ₗ[k] F.obj X :=
  (ξ X).symm.toLinearMap ∘ₗ (a.app Xᘁ).hom.dualMap ∘ₗ (ξ X).toLinearMap

def quasiFiberAlpha (hξ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (ξ Y).toLinearMap ∘ₗ (F.map f).hom =
    (F.map (rightAdjointMate f)).hom.dualMap ∘ₗ (ξ X).toLinearMap) :
    End F where
  app X := ModuleCat.ofHom (F.quasiFiberAlphaApp J e ξ X)
  naturality X Y f := by
    have h1 := J.hom.naturality ((𝟙 Yᘁ, f) : (Yᘁ, X) ⟶ (Yᘁ, Y))
    have h2 := J.hom.naturality ((rightAdjointMate f, 𝟙 X) : (Yᘁ, X) ⟶ (Xᘁ, X))
    simp only [comp_obj, prod_obj, tensor_obj, comp_map, prod_map, tensor_map, map_id,
      id_tensorHom, tensorHom_id] at h1 h2
    have hJ : F.obj Yᘁ ◁ F.map f ≫ J.hom.app (Yᘁ, Y) ≫ F.map (ε_ Y Yᘁ) ≫ e.hom =
        F.map (rightAdjointMate f) ▷ F.obj X ≫ J.hom.app (Xᘁ, X) ≫ F.map (ε_ X Xᘁ) ≫ e.hom := by
      rw [reassoc_of% h1, reassoc_of% h2, ← F.map_comp_assoc, ← F.map_comp_assoc,
        rightAdjointMate_comp_evaluation]
    ext x
    apply (ξ Y).injective
    have h := LinearMap.congr_fun (hξ f) (F.quasiFiberAlphaApp J e ξ X x)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    simp only [ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply, h]
    ext y
    have hy : (J.hom.app (Yᘁ, Y) ≫ F.map (ε_ Y Yᘁ) ≫ e.hom).hom (y ⊗ₜ[k] (F.map f).hom x) =
        (J.hom.app (Xᘁ, X) ≫ F.map (ε_ X Xᘁ) ≫ e.hom).hom
          ((F.map (rightAdjointMate f)).hom y ⊗ₜ[k] x) :=
      congrArg (fun g => g.hom (y ⊗ₜ[k] x)) hJ
    simpa only [quasiFiberAlphaApp, prod_obj, comp_obj, tensor_obj, ModuleCat.hom_comp,
      LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, LinearEquiv.apply_symm_apply,
      LinearMap.flip_apply, TensorProduct.curry_apply, LinearMap.dualMap_apply] using hy

def quasiFiberBeta (hξ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (ξ Y).toLinearMap ∘ₗ (F.map f).hom =
    (F.map (rightAdjointMate f)).hom.dualMap ∘ₗ (ξ X).toLinearMap) :
    End F where
  app X := ModuleCat.ofHom (F.quasiFiberBetaApp J e ξ X)
  naturality X Y f := by
    have h1 := J.inv.naturality ((f, 𝟙 Xᘁ) : (X, Xᘁ) ⟶ (Y, Xᘁ))
    have h2 := J.inv.naturality ((𝟙 Y, rightAdjointMate f) : (Y, Yᘁ) ⟶ (Y, Xᘁ))
    simp only [comp_obj, prod_obj, tensor_obj, comp_map, prod_map, tensor_map, map_id,
      id_tensorHom, tensorHom_id] at h1 h2
    have ht : e.inv ≫ F.map (η_ X Xᘁ) ≫ J.inv.app (X, Xᘁ) ≫ F.map f ▷ F.obj Xᘁ =
        e.inv ≫ F.map (η_ Y Yᘁ) ≫ J.inv.app (Y, Yᘁ) ≫ F.obj Y ◁ F.map (rightAdjointMate f) := by
      rw [← h1, ← h2, ← F.map_comp_assoc, ← F.map_comp_assoc,
        coevaluation_comp_rightAdjointMate]
    have ht' := congrArg (fun g => g.hom (1 : k)) ht
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at ht'
    ext x
    have h := LinearMap.congr_fun (hξ f) x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
    simp only [quasiFiberBetaApp, ModuleCat.hom_comp, ModuleCat.hom_ofHom, LinearMap.comp_apply,
      LinearEquiv.coe_coe, h]
    generalize (J.inv.app (X, Xᘁ)).hom ((F.map (η_ X Xᘁ)).hom (e.inv.hom 1)) = t at ht' ⊢
    generalize (J.inv.app (Y, Yᘁ)).hom ((F.map (η_ Y Yᘁ)).hom (e.inv.hom 1)) = t' at ht' ⊢
    have ht'' : LinearMap.rTensor (F.obj Xᘁ) (F.map f).hom t =
        LinearMap.lTensor (F.obj Y) (F.map (rightAdjointMate f)).hom t' := ht'
    calc TensorProduct.rid k (F.obj Y) (LinearMap.lTensor (F.obj Y)
          ((F.map (rightAdjointMate f)).hom.dualMap (ξ X x)) t')
        = TensorProduct.rid k (F.obj Y) (LinearMap.lTensor (F.obj Y) (ξ X x)
            (LinearMap.lTensor (F.obj Y) (F.map (rightAdjointMate f)).hom t')) := by
          rw [← LinearMap.lTensor_comp_apply]; rfl
      _ = TensorProduct.rid k (F.obj Y) (LinearMap.lTensor (F.obj Y) (ξ X x)
            (LinearMap.rTensor (F.obj Xᘁ) (F.map f).hom t)) := by rw [ht'']
      _ = (F.map f).hom
            (TensorProduct.rid k (F.obj X) (LinearMap.lTensor (F.obj X) (ξ X x) t)) := by
          clear ht' ht''
          induction t using TensorProduct.induction_on with
          | zero => simp only [map_zero]
          | tmul a b =>
            simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, TensorProduct.rid_tmul]
            exact ((F.map f).hom.map_smul _ _).symm
          | add a b ha hb => simp only [LinearMap.map_add, LinearEquiv.map_add, ha, hb]

def quasiFiberAntipode (hξ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), (ξ Y).toLinearMap ∘ₗ (F.map f).hom =
    (F.map (rightAdjointMate f)).hom.dualMap ∘ₗ (ξ X).toLinearMap) :
    End F →ₗ[k] End F where
  toFun a :=
    { app := fun X => ModuleCat.ofHom (F.quasiFiberAntipodeApp ξ a X)
      naturality := fun X Y f => by
        ext x
        apply (ξ Y).injective
        ext y
        have h := LinearMap.congr_fun (hξ f)
        have ha := congrArg (fun g => g.hom y) (a.naturality (rightAdjointMate f))
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at ha
        simp only [quasiFiberAntipodeApp, ModuleCat.ofHom_comp, ModuleCat.of_coe, Category.assoc,
          ModuleCat.hom_comp, ConcreteCategory.hom_ofHom, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, h, LinearMap.dualMap_apply', LinearEquiv.apply_symm_apply, ha] }
  map_add' a b := NatTrans.ext <| funext fun X => ModuleCat.hom_ext <| LinearMap.ext fun x => by
    change F.quasiFiberAntipodeApp ξ (a + b) X x =
      F.quasiFiberAntipodeApp ξ a X x + F.quasiFiberAntipodeApp ξ b X x
    apply (ξ X).injective
    ext y
    have h : (a + b).app Xᘁ = a.app Xᘁ + b.app Xᘁ := rfl
    simp only [quasiFiberAntipodeApp, h, ModuleCat.hom_add, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearMap.dualMap_apply', LinearEquiv.apply_symm_apply,
      LinearMap.add_apply, _root_.map_add]
  map_smul' c a := NatTrans.ext <| funext fun X => ModuleCat.hom_ext <| LinearMap.ext fun x => by
    change F.quasiFiberAntipodeApp ξ (c • a) X x = c • F.quasiFiberAntipodeApp ξ a X x
    apply (ξ X).injective
    ext y
    have h : (c • a).app Xᘁ = c • a.app Xᘁ := rfl
    simp only [quasiFiberAntipodeApp, h, ModuleCat.hom_smul, LinearMap.coe_comp,
      LinearEquiv.coe_coe, Function.comp_apply, LinearMap.dualMap_apply',
      LinearEquiv.apply_symm_apply, LinearMap.coe_smul, Pi.smul_apply, _root_.map_smul, smul_eq_mul,
      LinearMap.smul_apply]

end CategoryTheory.Functor
