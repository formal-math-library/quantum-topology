/-
The 2-cells on a product of factors at pure tensors.
-/
import Canon.Lemmas.BordismPresentation.Presentation.ModularObject.Data
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.Cells

/-!
# Twists of two factors at pure tensors

In the data of a category the 1-cells on products have values at pure tensors which are tensor
products in the category.  Read through these identifications the change of brackets is the
associator, the half twist of the first two factors is the braiding and the twist of their product
is the twist of the tensor product.

## Main definitions

* `PlanarBook.times K F`: the product of an object and the value of `F`, and
  `PlanarBook.timesIso K F x p`, `PlanarBook.timesIso₂ K F x y p`, its values at pure tensors.

## Main results

* `PlanarBook.appIso_tensorHomIso_whiskerRight`: products of 2-cells at pure tensors.
* `PlanarBook.appIso_halfTwistFirst`, `PlanarBook.appIso_pairTwistFirst`: the half twist and the
  twist of the first two factors.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.PlanarBook

open FinSemisimpleLinCat DeligneSymMonBicat BordismPresentation ModularObjectOfCategory

variable {k : Type w} [Field k] {V : DeligneSymMonBicat.{w, v, u} k}
  {A : FinSemisimpleLinCat.{w, v, u} k} [MonoidalCategory A] [BraidedCategory A]
  (K : V.BraidedCells A) {P Q : FinSemisimpleLinCat.{w, v, u} k}

open MonoidalCategory in
/-- The product of the values of two 1-cells at a pure tensor. -/
def pairIso (G : Q ⟶ A) (F : P ⟶ A) (q : Q) (p : P) :
    (V.monoidal.tensorHom G F ≫ K.m).functor.obj (V.box.pure q p) ≅
      G.functor.obj q ⊗ F.functor.obj p :=
  K.m.functor.mapIso (V.box.mapPure G F q p) ≪≫ (K.μ _ _).symm

open MonoidalCategory in
/-- A product of invertible 2-cells at a pure tensor. -/
theorem appIso_tensorHomIso_whiskerRight {G G' : Q ⟶ A} {F F' : P ⟶ A} (e₁ : G ≅ G') (e₂ : F ≅ F')
    (q : Q) (p : P) :
    appIso (Bicategory.whiskerRightIso (V.monoidal.tensorHomIso e₁ e₂) K.m) (V.box.pure q p) =
      pairIso K G F q p ≪≫ (appIso e₁ q ⊗ᵢ appIso e₂ p) ≪≫ (pairIso K G' F' q p).symm := by
  ext
  change NatTrans.app (Bicategory.whiskerRightIso (V.monoidal.tensorHomIso e₁ e₂) K.m).hom
      (V.box.pure q p) = (pairIso K G F q p).hom ≫
    (NatTrans.app e₁.hom q ⊗ₘ NatTrans.app e₂.hom p) ≫ (pairIso K G' F' q p).inv
  rw [Bicategory.whiskerRightIso_hom, app_whiskerRight, app_tensorHomIso_pure]
  simp only [pairIso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Functor.mapIso_hom,
    Functor.mapIso_inv, Functor.map_comp, Category.assoc]
  have h := K.μ_natural (NatTrans.app e₁.hom q) (NatTrans.app e₂.hom p)
  rw [reassoc_of% h, Iso.inv_hom_id_assoc]

omit [MonoidalCategory A] [BraidedCategory A] in
/-- The component of a left whiskering of an invertible 2-cell. -/
theorem appIso_whiskerLeftIso (F : P ⟶ Q) {G G' : Q ⟶ A} (e : G ≅ G') (x : P) :
    appIso (Bicategory.whiskerLeftIso F e) x = appIso e (F.functor.obj x) :=
  rfl

omit [MonoidalCategory A] [BraidedCategory A] in
/-- The component of a right whiskering of an invertible 2-cell. -/
theorem appIso_whiskerRightIso {F F' : P ⟶ Q} (e : F ≅ F') (G : Q ⟶ A) (x : P) :
    appIso (Bicategory.whiskerRightIso e G) x = G.functor.mapIso (appIso e x) :=
  Iso.ext rfl

open MonoidalCategory in
/-- The inverse associativity isomorphism of the cells. -/
theorem assocIso_inv (x y z : A) :
    (K.assocIso x y z).inv =
      (K.μ x (K.mul y z)).inv ≫ x ◁ (K.μ y z).inv ≫ (α_ x y z).inv ≫ (K.μ x y).hom ▷ z ≫
        (K.μ (K.mul x y) z).hom := by
  rw [← cancel_epi (K.assocIso x y z).hom, Iso.hom_inv_id, K.assocIso_hom]
  simp

variable (θ : 𝟭 A.carrier ≅ 𝟭 A.carrier)
  {Δ : A ⟶ V.monoidal.tensorObj A A} {cap : A ⟶ V.monoidal.tensorUnit.unit}
  (adjm : K.m.functor ⊣ Δ.functor) (adje : K.e.functor ⊣ cap.functor)
  (tA : LinearTrace k A.carrier) (t₂ : LinearTrace k (V.monoidal.tensorObj A A).carrier)
  (t₁ : LinearTrace k V.monoidal.tensorUnit.unit.carrier)

/-- The product of an object and the value of a 1-cell. -/
abbrev times (F : P ⟶ A) : V.monoidal.tensorObj A P ⟶ A :=
  V.monoidal.tensorHom (𝟙 A) F ≫ K.m

open MonoidalCategory in
/-- The value of the product of an object and the value of a 1-cell at a pure tensor. -/
def timesIso (F : P ⟶ A) (x : A) (p : P) :
    (times K F).functor.obj (V.box.pure x p) ≅ x ⊗ F.functor.obj p :=
  pairIso K (𝟙 A) F x p

open MonoidalCategory in
/-- The value of the product of two objects and the value of a 1-cell at a pure tensor. -/
def timesIso₂ (F : P ⟶ A) (x y : A) (p : P) :
    (times K (times K F)).functor.obj (V.box.pure x (V.box.pure y p)) ≅
      x ⊗ (y ⊗ F.functor.obj p) :=
  timesIso K (times K F) x (V.box.pure y p) ≪≫
    MonoidalCategory.whiskerLeftIso x (timesIso K F y p)

open MonoidalCategory in
/-- The value of the product of two objects and the value of a 1-cell at a pure tensor, bracketed
to the left. -/
def leftIso (F : P ⟶ A) (x y : A) (p : P) :
    (V.monoidal.tensorHom K.m F ≫ K.m).functor.obj (V.box.pure (V.box.pure x y) p) ≅
      (x ⊗ y) ⊗ F.functor.obj p :=
  pairIso K K.m F (V.box.pure x y) p ≪≫
    MonoidalCategory.whiskerRightIso (K.μ x y).symm (F.functor.obj p)

/-- The change of brackets at a pure tensor. -/
theorem appIso_regroup (F : P ⟶ A) (x y : A) (p : P) :
    let r : V.monoidal.assocApp A A P ≫ times K (times K F) ≅ V.monoidal.tensorHom K.m F ≫ K.m :=
      regroup (data K θ adjm adje tA t₂ t₁) F
    appIso r (V.box.pure (V.box.pure x y) p) =
      (times K (times K F)).functor.mapIso (V.assocPure x y p) ≪≫ timesIso₂ K F x y p ≪≫
        (MonoidalCategory.associator x y (F.functor.obj p)).symm ≪≫ (leftIso K F x y p).symm := by
  intro r
  have hr : r = whiskerLeftIso (V.monoidal.assocApp A A P) (whiskerRightIso
      (V.monoidal.tensorCompLeft A (V.monoidal.tensorHom (𝟙 A) F) K.m) K.m) ≪≫
    whiskerLeftIso _ (α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (V.monoidal.assocNat (𝟙 A) (𝟙 A) F).symm
      (V.monoidal.tensorHom (𝟙 A) K.m ≫ K.m) ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ K.α.symm ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso
      (tensorator V.monoidal.tensor (V.monoidal.tensorHom (𝟙 A) (𝟙 A)) K.m F (𝟙 A) ≪≫
        V.monoidal.tensorHomIso
          (whiskerRightIso (V.monoidal.tensorIdIso A A) K.m ≪≫ λ_ K.m) (ρ_ F))
      K.m := rfl
  rw [hr]
  simp only [appIso_trans, appIso_symm, appIso_associator, appIso_whiskerLeftIso,
    appIso_whiskerRightIso]
  let ea := V.assocPure x y p
  let eb := V.box.mapPure (V.monoidal.tensorHom (𝟙 A) (𝟙 A)) F (V.box.pure x y) p ≪≫
    V.pureIso (V.box.mapPure (𝟙 A) (𝟙 A) x y) (Iso.refl (F.functor.obj p))
  rw [appIso_of_iso (V.monoidal.tensorCompLeft A (V.monoidal.tensorHom (𝟙 A) F) K.m) ea,
    appIso_of_iso K.α eb]
  simp only [appIso_assocNat_pure, appIso_tensorHomIso_pure, appIso_tensorator_pure,
    appIso_tensorCompLeft_pure, appIso_tensorIdIso_pure, appIso_trans, appIso_whiskerRightIso,
    K.appIso_assoc, ea, eb,
    categoryStruct_comp_functor, categoryStruct_id_functor, Functor.comp_obj, Functor.id_obj]
  simp only [Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp, Iso.trans_symm,
    Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc,
    mapIso_pureIso, pureIso_symm, Iso.refl_symm, Iso.refl_trans,
    Functor.mapIso_refl]
  have h1 : K.m.functor.mapIso (V.pureIso (K.m.functor.mapIso (V.box.mapPure (𝟙 A) (𝟙 A) x y) ≪≫
      appIso (λ_ K.m) (V.box.pure x y)) (appIso (ρ_ F) p)) =
      K.m.functor.mapIso (V.pureIso (K.m.functor.mapIso (V.box.mapPure (𝟙 A) (𝟙 A) x y))
        (Iso.refl (F.functor.obj p))) := by
    congr 2
    exact Iso.trans_refl _
  rw [h1]
  erw [Iso.symm_self_id_assoc]
  ext
  simp only [timesIso₂, timesIso, leftIso, pairIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.symm_inv, Iso.trans_inv, Functor.mapIso_inv]
  have h2 : K.m.functor.map (V.pureIso (Iso.refl x)
      (K.m.functor.mapIso (V.box.mapPure (𝟙 A) F y p))).hom =
      (K.μ x ((times K F).functor.obj (V.box.pure y p))).inv ≫ MonoidalCategoryStruct.whiskerLeft x
        (K.m.functor.map (V.box.mapPure (𝟙 A) F y p).hom) ≫
          (K.μ x (K.mul y (F.functor.obj p))).hom := by
    refine (K.mulMap_eq (𝟙 x) (K.m.functor.map (V.box.mapPure (𝟙 A) F y p).hom)).trans ?_
    rw [MonoidalCategory.id_tensorHom]
    rfl
  refine (congrArg (fun t => K.m.functor.map _ ≫ K.m.functor.map _ ≫ t ≫
    (K.assocIso x y (F.functor.obj p)).inv ≫ K.m.functor.map _) h2).trans ?_
  rw [assocIso_inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, MonoidalCategory.whiskerLeftIso_hom,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, MonoidalCategory.whiskerLeft_comp]
  rfl

/-- The inverse change of brackets at a pure tensor. -/
theorem appIso_ungroup (F : P ⟶ A) (x y : A) (p : P) :
    let r : times K (times K F) ≅ V.monoidal.assocInvApp A A P ≫ V.monoidal.tensorHom K.m F ≫ K.m :=
      ungroup (data K θ adjm adje tA t₂ t₁) F
    appIso r (V.box.pure x (V.box.pure y p)) =
      timesIso₂ K F x y p ≪≫ (MonoidalCategory.associator x y (F.functor.obj p)).symm ≪≫
        (leftIso K F x y p).symm ≪≫ ((V.monoidal.tensorHom K.m F ≫ K.m).functor.mapIso
          (V.box.assocInvPure (V.assocPure x y p))).symm := by
  intro r
  let r' : V.monoidal.assocApp A A P ≫ times K (times K F) ≅ V.monoidal.tensorHom K.m F ≫ K.m :=
    regroup (data K θ adjm adje tA t₂ t₁) F
  have hr : r = (λ_ _).symm ≪≫
      Bicategory.whiskerRightIso (V.monoidal.assocCounitIso A A P).symm (times K (times K F)) ≪≫
        α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso (V.monoidal.assocInvApp A A P) r' := rfl
  rw [hr]
  simp only [appIso_trans, appIso_symm, appIso_associator, appIso_whiskerLeftIso,
    appIso_whiskerRightIso]
  rw [appIso_of_iso r' (V.box.assocInvPure (V.assocPure x y p)), appIso_assocCounitIso_pure,
    appIso_regroup K θ adjm adje tA t₂ t₁ F x y p]
  simp only [categoryStruct_comp_functor, mapIso_comp, Functor.mapIso_trans, Functor.mapIso_symm,
    Iso.trans_symm, Iso.trans_assoc]
  rw [show appIso (λ_ (times K (times K F))) (V.box.pure x (V.box.pure y p)) = Iso.refl _ from rfl]
  erw [Iso.refl_trans, Iso.refl_trans, Iso.symm_self_id_assoc, Iso.symm_self_id_assoc]

/-- The twist of the product of the first two factors at a pure tensor. -/
theorem appIso_pairTwistFirst (F : P ⟶ A) (x y : A) (p : P) :
    let r : times K (times K F) ≅ times K (times K F) :=
      pairTwistFirst (data K θ adjm adje tA t₂ t₁) F
    appIso r (V.box.pure x (V.box.pure y p)) =
      timesIso₂ K F x y p ≪≫ (MonoidalCategory.associator x y (F.functor.obj p)).symm ≪≫
        MonoidalCategory.whiskerRightIso (θ.app (MonoidalCategory.tensorObj x y))
          (F.functor.obj p) ≪≫ MonoidalCategory.associator x y (F.functor.obj p) ≪≫
            (timesIso₂ K F x y p).symm := by
  intro r
  let u : times K (times K F) ≅ V.monoidal.assocInvApp A A P ≫ V.monoidal.tensorHom K.m F ≫ K.m :=
    ungroup (data K θ adjm adje tA t₂ t₁) F
  let t : K.m ≅ K.m :=
    (ρ_ K.m).symm ≪≫ Bicategory.whiskerLeftIso K.m (twistCell θ) ≪≫ ρ_ K.m
  have hr : r = u ≪≫ Bicategory.whiskerLeftIso (V.monoidal.assocInvApp A A P)
      (Bicategory.whiskerRightIso (V.monoidal.tensorHomIso t (Iso.refl F)) K.m) ≪≫ u.symm := rfl
  rw [hr]
  simp only [appIso_trans, appIso_symm, appIso_whiskerLeftIso]
  rw [appIso_ungroup K θ adjm adje tA t₂ t₁ F x y p,
    appIso_of_iso _ (V.box.assocInvPure (V.assocPure x y p)), appIso_tensorHomIso_whiskerRight]
  simp only [Iso.trans_symm, Iso.trans_assoc, Iso.symm_symm_eq, Iso.symm_self_id_assoc, leftIso]
  have ht : (appIso t (V.box.pure x y)).hom = θ.hom.app (K.mul x y) :=
    (Category.id_comp _).trans (Category.comp_id _)
  ext
  simp only [Iso.trans_hom, Iso.symm_hom, MonoidalCategory.whiskerRightIso_hom,
    MonoidalCategory.whiskerRightIso_inv, Iso.symm_inv, MonoidalCategory.tensorIso_hom, appIso_refl,
    Iso.refl_hom, MonoidalCategory.tensorHom_id, ht, Iso.app_hom]
  congr 2
  have hn : (K.μ x y).hom ≫ θ.hom.app (K.mul x y) =
      θ.hom.app (MonoidalCategory.tensorObj x y) ≫ (K.μ x y).hom := θ.hom.naturality (K.μ x y).hom
  rw [← MonoidalCategory.comp_whiskerRight_assoc, ← MonoidalCategory.comp_whiskerRight_assoc, hn,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The exchange of the first two factors at a pure tensor. -/
def swapPure (V : DeligneSymMonBicat.{w, v, u} k) (x y : A) (p : P) :
    (V.monoidal.assocInvApp A A P ≫ V.monoidal.tensorHom (V.symmetric.braiding.bApp A A) (𝟙 P) ≫
      V.monoidal.assocApp A A P).functor.obj (V.box.pure x (V.box.pure y p)) ≅
      V.box.pure y (V.box.pure x p) :=
  (V.monoidal.assocApp A A P).functor.mapIso
    ((V.monoidal.tensorHom (V.symmetric.braiding.bApp A A) (𝟙 P)).functor.mapIso
        (V.box.assocInvPure (V.assocPure x y p)) ≪≫
      V.box.mapPure (V.symmetric.braiding.bApp A A) (𝟙 P) (V.box.pure x y) p ≪≫
        V.pureIso (V.braidPure x y) (Iso.refl p)) ≪≫ V.assocPure y x p

/-- The half twist of the first two factors at a pure tensor. -/
theorem appIso_halfTwistFirst (F : P ⟶ A) (x y : A) (p : P) :
    let r : times K (times K F) ≅ (V.monoidal.assocInvApp A A P ≫
        V.monoidal.tensorHom (V.symmetric.braiding.bApp A A) (𝟙 P) ≫
          V.monoidal.assocApp A A P) ≫ times K (times K F) :=
      halfTwistFirst (data K θ adjm adje tA t₂ t₁) F
    appIso r (V.box.pure x (V.box.pure y p)) =
      timesIso₂ K F x y p ≪≫ (MonoidalCategory.associator x y (F.functor.obj p)).symm ≪≫
        MonoidalCategory.whiskerRightIso (BraidedCategory.braiding x y) (F.functor.obj p) ≪≫
          MonoidalCategory.associator y x (F.functor.obj p) ≪≫ (timesIso₂ K F y x p).symm ≪≫
            ((times K (times K F)).functor.mapIso (swapPure V x y p)).symm := by
  intro r
  let u : times K (times K F) ≅ V.monoidal.assocInvApp A A P ≫ V.monoidal.tensorHom K.m F ≫ K.m :=
    ungroup (data K θ adjm adje tA t₂ t₁) F
  let g : V.monoidal.assocApp A A P ≫ times K (times K F) ≅ V.monoidal.tensorHom K.m F ≫ K.m :=
    regroup (data K θ adjm adje tA t₂ t₁) F
  let w := Bicategory.whiskerRightIso (V.monoidal.tensorHomIso K.c (λ_ F).symm ≪≫
      (tensorator V.monoidal.tensor (V.symmetric.braiding.bApp A A) K.m (𝟙 P) F).symm) K.m ≪≫
    α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ g.symm ≪≫ (α_ _ _ _).symm
  have hr : r = u ≪≫ Bicategory.whiskerLeftIso (V.monoidal.assocInvApp A A P) w ≪≫
    (α_ _ _ _).symm := rfl
  rw [hr]
  simp only [appIso_trans, appIso_symm, appIso_whiskerLeftIso]
  rw [appIso_ungroup K θ adjm adje tA t₂ t₁ F x y p,
    appIso_of_iso w (V.box.assocInvPure (V.assocPure x y p))]
  simp only [w, appIso_trans, appIso_symm, appIso_whiskerLeftIso, appIso_whiskerRightIso]
  rw [appIso_of_iso g (V.box.mapPure (V.symmetric.braiding.bApp A A) (𝟙 P) (V.box.pure x y) p ≪≫
        V.pureIso (V.braidPure x y) (Iso.refl p)), appIso_regroup K θ adjm adje tA t₂ t₁ F y x p,
    appIso_tensorHomIso_pure, appIso_tensorator_pure]
  rw [K.appIso_braid, appIso_associator, appIso_associator, appIso_associator]
  simp only [categoryStruct_comp_functor, Functor.mapIso_trans, Functor.mapIso_symm, mapIso_comp,
    Iso.trans_symm, Iso.symm_symm_eq, Iso.trans_assoc, Iso.symm_self_id_assoc, mapIso_pureIso,
    leftIso, swapPure, pairIso]
  erw [Iso.refl_trans, Iso.symm_self_id_assoc, Iso.symm_self_id_assoc, Iso.refl_trans,
    Iso.trans_refl, mapIso_pureIso_trans_assoc]
  have h1 : K.m.functor.mapIso (V.pureIso ((K.braidIso x y ≪≫
      (K.m.functor.mapIso (V.braidPure x y)).symm) ≪≫ K.m.functor.mapIso (V.braidPure x y))
        (appIso (λ_ F).symm p ≪≫ F.functor.mapIso (Iso.refl p))) =
      (K.μ (K.mul x y) (F.functor.obj p)).symm ≪≫
        MonoidalCategory.whiskerRightIso (K.braidIso x y) (F.functor.obj p) ≪≫
          K.μ (K.mul y x) (F.functor.obj p) := by
    have hF : appIso (λ_ F).symm p ≪≫ F.functor.mapIso (Iso.refl p) =
        Iso.refl (F.functor.obj p) := by
      rw [Functor.mapIso_refl]
      exact Iso.trans_refl _
    rw [hF, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
    ext
    refine (K.mulMap_eq (K.braidIso x y).hom (𝟙 (F.functor.obj p))).trans ?_
    rw [MonoidalCategory.tensorHom_id]
    rfl
  have h2 {Z : A} (z : MonoidalCategory.tensorObj (MonoidalCategory.tensorObj y x)
      (F.functor.obj p) ≅ Z) :
      (MonoidalCategory.whiskerRightIso (K.μ x y).symm (F.functor.obj p)).symm ≪≫
        K.μ (K.mul x y) (F.functor.obj p) ≪≫ ((K.μ (K.mul x y) (F.functor.obj p)).symm ≪≫
        MonoidalCategory.whiskerRightIso (K.braidIso x y) (F.functor.obj p) ≪≫
          K.μ (K.mul y x) (F.functor.obj p)) ≪≫ (K.μ (K.mul y x) (F.functor.obj p)).symm ≪≫
            MonoidalCategory.whiskerRightIso (K.μ y x).symm (F.functor.obj p) ≪≫ z =
      MonoidalCategory.whiskerRightIso (BraidedCategory.braiding x y) (F.functor.obj p) ≪≫ z := by
    ext
    simp [BraidedCells.braidIso]
  rw [h1]
  exact congrArg (fun t => timesIso₂ K F x y p ≪≫
    (MonoidalCategory.associator x y (F.functor.obj p)).symm ≪≫ t) (h2 _)

end FurtherProofs.PlanarBook

end
