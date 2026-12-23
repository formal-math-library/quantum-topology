import Canon.PrTensor.Presentation.Proofs.DualLabels.RestrictedTarget

/-!
# Restricted identities tensored with identities, before the evaluation and after the coevaluation

For a product `H` of `F` and an identity, the label of an identity restricted along `F` tensored
with an identity is the label of the identity of the product restricted along `H`, and whiskering
the counit by it gives the label of the restricted evaluation, whiskering the unit that of the
restricted coevaluation.

* `BraidedDualizability.DualLabels.Labels.restricted_whiskerRight`, `whiskerLeft_restricted`,
  `restrictedTarget_whiskerRight`, `whiskerLeft_restrictedTarget`
* `BraidedDualizability.DualLabels.Labels.exists_restricted_comp`, `exists_comp_restrictedTarget`
* `BraidedDualizability.DualLabels.Labels.restricted_whiskerRight_counit`,
  `whiskerLeft_restrictedTarget_counit`, `unit_restrictedTarget_whiskerRight`,
  `unit_whiskerLeft_restricted`
-/

universe w' w u

open CategoryTheory MonoidalCategory PrTensor
open Canon.Bridge.PrTensorCells

namespace BraidedDualizability

attribute [local instance] brBraided PrTensor.sectLMonoidal PrTensor.sectRMonoidal

variable {k : Type u} [Field k]

namespace DualLabels.Labels

variable {R : SubBrTens k} {C : Type w} [Category.{w'} C] [MonoidalCategory C] (L : Labels R C)
  (hR : HasBopCells R)

section Tensor

variable {X Y W X₁ Y₁ W₁ : R.Obj}
  (π : BrTensCat.Product X.1 Y.1 W.1)
  (H : (br W.1).carrier ⥤ (br W₁.1).carrier) [H.Braided] (hH : Canon.IsCocontinuousLinear k H)

section Left

variable (π₁ : BrTensCat.Product X₁.1 Y.1 W₁.1)
  (F : (br X.1).carrier ⥤ (br X₁.1).carrier) [F.Braided] (hF : Canon.IsCocontinuousLinear k F)
  (a : Objects.inFst π ⋙ H ≅ F ⋙ Objects.inFst π₁) (ha : NatTrans.IsMonoidal a.hom)
  (b : Objects.inSnd π ⋙ H ≅ 𝟭 (br Y.1).carrier ⋙ Objects.inSnd π₁)
  (hb : NatTrans.IsMonoidal b.hom)

include ha hb

/-- A restricted identity tensored with an identity is the restricted identity of the product. -/
theorem restricted_whiskerRight :
    L.restricted hR F hF ▷ L.obj Y ≫ (L.productIso π₁).hom =
      (L.productIso π).hom ≫ L.restricted hR H hH := by
  obtain ⟨p⟩ := Objects.exists_product_source π π₁ (F := F) (F' := 𝟭 (br Y.1).carrier) (H := H)
    hF (Objects.isCocontinuousLinear_id Y.1) hH a b ha hb (CentralStructureIso.refl _)
    (Objects.restrictSourceIdIso _ _)
  have h := L.productIso_naturality (D := ⟨_, hR.one_of_toTensCat_eq X₁.2 X.2 X₁.2 rfl⟩)
    (E := ⟨_, R.one_regular Y.2⟩) (F := ⟨_, hR.one_of_toTensCat_eq W₁.2 W.2 W₁.2 rfl⟩) p
  rw [L.arr_regular, tensorHom_id] at h
  exact h

/-- An identity restricted on the second side tensored with an identity is the identity of the
product restricted on the second side. -/
theorem restrictedTarget_whiskerRight :
    L.restrictedTarget hR F hF ▷ L.obj Y ≫ (L.productIso π).hom =
      (L.productIso π₁).hom ≫ L.restrictedTarget hR H hH := by
  obtain ⟨p⟩ := Objects.exists_product_target π π₁ (F := F) (F' := 𝟭 (br Y.1).carrier) (H := H)
    hF (Objects.isCocontinuousLinear_id Y.1) hH a b ha hb (CentralStructureIso.refl _)
    (Objects.restrictTargetIdIso _ _)
  have h := L.productIso_naturality (D := ⟨_, hR.one_of_toTensCat_eq X₁.2 X₁.2 X.2 rfl⟩)
    (E := ⟨_, R.one_regular Y.2⟩) (F := ⟨_, hR.one_of_toTensCat_eq W₁.2 W₁.2 W.2 rfl⟩) p
  rw [L.arr_regular, tensorHom_id] at h
  exact h

end Left

section Right

variable (π₁ : BrTensCat.Product X.1 Y₁.1 W₁.1)
  (F : (br Y.1).carrier ⥤ (br Y₁.1).carrier) [F.Braided] (hF : Canon.IsCocontinuousLinear k F)
  (a : Objects.inFst π ⋙ H ≅ 𝟭 (br X.1).carrier ⋙ Objects.inFst π₁)
  (ha : NatTrans.IsMonoidal a.hom)
  (b : Objects.inSnd π ⋙ H ≅ F ⋙ Objects.inSnd π₁) (hb : NatTrans.IsMonoidal b.hom)

include ha hb

/-- An identity tensored with a restricted identity is the restricted identity of the product. -/
theorem whiskerLeft_restricted :
    L.obj X ◁ L.restricted hR F hF ≫ (L.productIso π₁).hom =
      (L.productIso π).hom ≫ L.restricted hR H hH := by
  obtain ⟨p⟩ := Objects.exists_product_source π π₁ (F := 𝟭 (br X.1).carrier) (F' := F) (H := H)
    (Objects.isCocontinuousLinear_id X.1) hF hH a b ha hb (Objects.restrictSourceIdIso _ _)
    (CentralStructureIso.refl _)
  have h := L.productIso_naturality (D := ⟨_, R.one_regular X.2⟩)
    (E := ⟨_, hR.one_of_toTensCat_eq Y₁.2 Y.2 Y₁.2 rfl⟩)
    (F := ⟨_, hR.one_of_toTensCat_eq W₁.2 W.2 W₁.2 rfl⟩) p
  rw [L.arr_regular, id_tensorHom] at h
  exact h

/-- An identity tensored with an identity restricted on the second side is the identity of the
product restricted on the second side. -/
theorem whiskerLeft_restrictedTarget :
    L.obj X ◁ L.restrictedTarget hR F hF ≫ (L.productIso π).hom =
      (L.productIso π₁).hom ≫ L.restrictedTarget hR H hH := by
  obtain ⟨p⟩ := Objects.exists_product_target π π₁ (F := 𝟭 (br X.1).carrier) (F' := F) (H := H)
    (Objects.isCocontinuousLinear_id X.1) hF hH a b ha hb (Objects.restrictTargetIdIso _ _)
    (CentralStructureIso.refl _)
  have h := L.productIso_naturality (D := ⟨_, R.one_regular X.2⟩)
    (E := ⟨_, hR.one_of_toTensCat_eq Y₁.2 Y₁.2 Y.2 rfl⟩)
    (F := ⟨_, hR.one_of_toTensCat_eq W₁.2 W₁.2 W.2 rfl⟩) p
  rw [L.arr_regular, id_tensorHom] at h
  exact h

end Right

end Tensor

section Restrict

variable {Z W W₁ : R.Obj} (H : (br W.1).carrier ⥤ (br W₁.1).carrier) [H.Braided]
  (hH : Canon.IsCocontinuousLinear k H)

/-- A restricted identity followed by an algebra labels that algebra restricted on the first
side. -/
theorem exists_restricted_comp (E : R.One W₁ Z) :
    ∃ h : R.one (algBack (Objects.restrictSource (alg E.1) H hH)),
      L.restricted hR H hH ≫ L.arr E = L.arr (X := W) (Y := Z) ⟨_, h⟩ := by
  obtain ⟨c⟩ := Objects.exists_composite_source H hH E.1 (CentralStructureIso.refl _)
  exact ⟨R.one_composite c (hR.one_of_toTensCat_eq W₁.2 W.2 W₁.2 rfl) E.2, L.arr_composite c⟩

/-- An algebra followed by an identity restricted on the second side labels that algebra
restricted on the second side. -/
theorem exists_comp_restrictedTarget (E : R.One Z W₁) :
    ∃ h : R.one (algBack (Objects.restrictTarget (alg E.1) H hH)),
      L.arr E ≫ L.restrictedTarget hR H hH = L.arr (X := Z) (Y := W) ⟨_, h⟩ := by
  obtain ⟨c⟩ := Objects.exists_composite_target H hH E.1 (CentralStructureIso.refl _)
  exact ⟨R.one_composite c E.2 (hR.one_of_toTensCat_eq W₁.2 W₁.2 W.2 rfl), L.arr_composite c⟩

end Restrict

section Exchange

variable {X Y WX WX' WY WY' U V : R.Obj}
  {G : (br X.1).carrier ⥤ (br Y.1).carrier} [G.Braided] (hG : Canon.IsCocontinuousLinear k G)
  {G' : (br (bopObj hR X).1).carrier ⥤ (br (bopObj hR Y).1).carrier} [G'.Braided]
  (hG' : Canon.IsCocontinuousLinear k G')

/-- The counit whiskered by the label of a functor is the label of the restricted evaluation. -/
theorem restricted_whiskerRight_counit {πY : BrTensCat.Product Y.1 (bopObj hR Y).1 WY.1}
    (π : BrTensCat.Product X.1 (bopObj hR Y).1 U.1)
    {H : (br U.1).carrier ⥤ (br WY.1).carrier} [H.Braided] (hH : Canon.IsCocontinuousLinear k H)
    (a : Objects.inFst π ⋙ H ≅ G ⋙ Objects.inFst πY) (ha : NatTrans.IsMonoidal a.hom)
    (b : Objects.inSnd π ⋙ H ≅ 𝟭 (br (bopObj hR Y).1).carrier ⋙ Objects.inSnd πY)
    (hb : NatTrans.IsMonoidal b.hom) :
    L.restricted hR G hG ▷ L.obj (bopObj hR Y) ≫ L.counit hR πY =
      (L.productIso π).hom ≫ L.restricted hR H hH ≫
        L.arr ⟨evaluation πY, hR.one_of_toTensCat_eq Y.2 WY.2 R.obj_vect rfl⟩ ≫ L.vectIso.inv := by
  rw [counit, reassoc_of% (L.restricted_whiskerRight hR π H hH πY G hG a ha b hb)]

/-- The counit whiskered on the other side by the label of a functor restricted on the second
side. -/
theorem whiskerLeft_restrictedTarget_counit {πX : BrTensCat.Product X.1 (bopObj hR X).1 WX.1}
    (π : BrTensCat.Product X.1 (bopObj hR Y).1 U.1)
    {H : (br WX.1).carrier ⥤ (br U.1).carrier} [H.Braided] (hH : Canon.IsCocontinuousLinear k H)
    (a : Objects.inFst πX ⋙ H ≅ 𝟭 (br X.1).carrier ⋙ Objects.inFst π)
    (ha : NatTrans.IsMonoidal a.hom)
    (b : Objects.inSnd πX ⋙ H ≅ G' ⋙ Objects.inSnd π) (hb : NatTrans.IsMonoidal b.hom) :
    L.obj X ◁ L.restrictedTarget hR G' hG' ≫ L.counit hR πX =
      (L.productIso π).hom ≫ L.restrictedTarget hR H hH ≫
        L.arr ⟨evaluation πX, hR.one_of_toTensCat_eq X.2 WX.2 R.obj_vect rfl⟩ ≫ L.vectIso.inv := by
  rw [counit, reassoc_of% (L.whiskerLeft_restrictedTarget hR πX H hH π G' hG' a ha b hb)]

/-- The unit whiskered by the label of a functor restricted on the second side is the label of
the restricted coevaluation. -/
theorem unit_restrictedTarget_whiskerRight {ρY : BrTensCat.Product (bopObj hR Y).1 Y.1 WY'.1}
    (ρ : BrTensCat.Product (bopObj hR X).1 Y.1 V.1)
    {H : (br V.1).carrier ⥤ (br WY'.1).carrier} [H.Braided] (hH : Canon.IsCocontinuousLinear k H)
    (a : Objects.inFst ρ ⋙ H ≅ G' ⋙ Objects.inFst ρY) (ha : NatTrans.IsMonoidal a.hom)
    (b : Objects.inSnd ρ ⋙ H ≅ 𝟭 (br Y.1).carrier ⋙ Objects.inSnd ρY)
    (hb : NatTrans.IsMonoidal b.hom) :
    L.unit hR ρY ≫ L.restrictedTarget hR G' hG' ▷ L.obj Y =
      L.vectIso.hom ≫
        L.arr ⟨coevaluation ρY, hR.one_of_toTensCat_eq Y.2 R.obj_vect WY'.2 rfl⟩ ≫
          L.restrictedTarget hR H hH ≫ (L.productIso ρ).inv := by
  rw [unit, Category.assoc, Category.assoc, ← cancel_mono (L.productIso ρ).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [L.restrictedTarget_whiskerRight hR ρ H hH ρY G' hG' a ha b hb, Iso.inv_hom_id_assoc]

/-- The unit whiskered on the other side by the label of a functor. -/
theorem unit_whiskerLeft_restricted {ρX : BrTensCat.Product (bopObj hR X).1 X.1 WX'.1}
    (ρ : BrTensCat.Product (bopObj hR X).1 Y.1 V.1)
    {H : (br WX'.1).carrier ⥤ (br V.1).carrier} [H.Braided] (hH : Canon.IsCocontinuousLinear k H)
    (a : Objects.inFst ρX ⋙ H ≅ 𝟭 (br (bopObj hR X).1).carrier ⋙ Objects.inFst ρ)
    (ha : NatTrans.IsMonoidal a.hom)
    (b : Objects.inSnd ρX ⋙ H ≅ G ⋙ Objects.inSnd ρ) (hb : NatTrans.IsMonoidal b.hom) :
    L.unit hR ρX ≫ L.obj (bopObj hR X) ◁ L.restricted hR G hG =
      L.vectIso.hom ≫
        L.arr ⟨coevaluation ρX, hR.one_of_toTensCat_eq X.2 R.obj_vect WX'.2 rfl⟩ ≫
          L.restricted hR H hH ≫ (L.productIso ρ).inv := by
  rw [unit, Category.assoc, Category.assoc, ← cancel_mono (L.productIso ρ).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [L.whiskerLeft_restricted hR ρX H hH ρ G hG a ha b hb, Iso.inv_hom_id_assoc]

end Exchange

end DualLabels.Labels

end BraidedDualizability
