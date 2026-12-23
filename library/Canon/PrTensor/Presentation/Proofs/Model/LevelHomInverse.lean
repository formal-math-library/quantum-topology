import Canon.PrTensor.Presentation.Proofs.Model.CollageInverse
import Canon.PrTensor.Presentation.Proofs.Model.LevelStringOps

/-!
# Inverting morphisms of level diagrams

When all functors of a morphism of level diagrams are equivalences, the inverse morphisms of
collages inherit comparisons of products and of unit cells, and give an inverse up to icons.

## Main definitions

* `BraidedDualizability.TensModel.LevelHom.inverse`: the inverse of a morphism all of whose
  functors are equivalences.
-/

universe u

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P]

namespace LevelHom

variable {L L' : LevelData k m P} (F : LevelHom L L')
  [∀ S i j h, ((F.hom S).app i j h).IsEquivalence]

/-- The comparison of products of the inverse. -/
def invν {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j)
    (X : (L'.collage T).Cell i j h) (Y : (L'.collage U).Cell i j h) :
    L.times s h (((F.hom T).invApp i j h).obj X) (((F.hom U).invApp i j h).obj Y) ≅
      ((F.hom W).invApp i j h).obj (L'.times s h X Y) :=
  ((F.hom W).app i j h).preimageIso
    ((F.ν s h _ _).symm ≪≫
      (L'.prod s).mapIso h ((F.hom T).counitAt h X) ((F.hom U).counitAt h Y) ≪≫
        ((F.hom W).counitAt h _).symm)

/-- The comparison of unit cells of the inverse. -/
def invOne {S : Fin m → Bool} (hS : IsColourEmpty S) {i j : P} (h : i ≤ j) :
    (L.one hS).cell i j h ≅ ((F.hom S).invApp i j h).obj ((L'.one hS).cell i j h) :=
  ((F.hom S).app i j h).preimageIso ((F.oneIso hS h).symm ≪≫ ((F.hom S).counitAt h _).symm)

/-- The image of the inverse comparison of products of colours. -/
theorem map_invν {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j)
    (X : (L'.collage T).Cell i j h) (Y : (L'.collage U).Cell i j h) :
    ((F.hom W).app i j h).map (F.invν s h X Y).hom ≫
        ((F.hom W).counitAt h (L'.times s h X Y)).hom =
      (F.ν s h _ _).inv ≫
        (L'.prod s).map h ((F.hom T).counitAt h X).hom ((F.hom U).counitAt h Y).hom := by
  rw [invν, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

/-- The image of the inverse comparison of unit cells. -/
theorem map_invOne {S : Fin m → Bool} (hS : IsColourEmpty S) {i j : P} (h : i ≤ j) :
    ((F.hom S).app i j h).map (F.invOne hS h).hom ≫
        ((F.hom S).counitAt h ((L'.one hS).cell i j h)).hom = (F.oneIso hS h).inv := by
  rw [invOne, Functor.preimageIso_hom, Functor.map_preimage, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [∀ S i j h, ((F.hom S).app i j h).IsEquivalence] in
/-- The inverse comparisons of products of colours are natural. -/
theorem ν_inv_naturality {T U W : Fin m → Bool} (s : IsColourSum T U W) {i j : P} (h : i ≤ j)
    {X X' : (L.collage T).Cell i j h} (f : X ⟶ X') {Y Y' : (L.collage U).Cell i j h}
    (g : Y ⟶ Y') :
    ((F.hom W).app i j h).map ((L.prod s).map h f g) ≫ (F.ν s h X' Y').inv =
      (F.ν s h X Y).inv ≫
        (L'.prod s).map h (((F.hom T).app i j h).map f) (((F.hom U).app i j h).map g) := by
  rw [Iso.comp_inv_eq, Category.assoc, F.ν_naturality s h f g, Iso.inv_hom_id_assoc]

/-- Inverse comparisons of products commute with multiplication. -/
theorem map_invμ_mulHom {S : Fin m → Bool} {i j l : P} (h : i ≤ j) (h' : j ≤ l)
    (X : (L'.collage S).Cell i j h) (Y : (L'.collage S).Cell j l h') :
    ((F.hom S).app i l (h.trans h')).map ((F.hom S).invμ h h' X Y).hom ≫
        ((F.hom S).counitAt (h.trans h') ((L'.collage S).mul h h' X Y)).hom =
      ((F.hom S).μ h h' _ _).inv ≫
        (L'.collage S).mulHom h h' ((F.hom S).counitAt h X).hom
          ((F.hom S).counitAt h' Y).hom :=
  (F.hom S).map_invμ h h' X Y

/-- The inverse morphism. -/
def inverse : LevelHom L' L where
  hom S := (F.hom S).inverse
  ν s _ _ h := F.invν s h
  oneIso hS _ _ h := F.invOne hS h
  ν_naturality {T U W} s {i j} h {X X'} f {Y Y'} g := by
    change (L.prod s).map h (((F.hom T).invApp i j h).map f) (((F.hom U).invApp i j h).map g) ≫
      _ = _ ≫ ((F.hom W).invApp i j h).map _
    apply ((F.hom W).app i j h).map_injective
    rw [← cancel_mono ((F.hom W).counitAt h (L'.times s h X' Y')).hom, Functor.map_comp,
      Functor.map_comp, Category.assoc, Category.assoc, (F.hom W).counit_naturality,
      F.map_invν, reassoc_of% (F.map_invν s h X Y), reassoc_of% (F.ν_inv_naturality s h _ _),
      CollageProduct.map_comp, (F.hom T).counit_naturality, (F.hom U).counit_naturality,
      ← CollageProduct.map_comp]
  ν_comp {T U W} s {i j l} h h' X Y X' Y' := by
    change ((L.prod s).interchange h h' _ _ _ _).hom ≫
        (L.prod s).map (h.trans h') ((F.hom T).invμ h h' X X').hom
          ((F.hom U).invμ h h' Y Y').hom ≫ (F.invν s (h.trans h') _ _).hom =
      (L.collage W).mulHom h h' (F.invν s h X Y).hom (F.invν s h' X' Y').hom ≫
        ((F.hom W).invμ h h' _ _).hom ≫ ((F.hom W).invApp i l (h.trans h')).map _
    apply ((F.hom W).app i l (h.trans h')).map_injective
    rw [← cancel_mono ((F.hom W).counitAt (h.trans h') _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.map_invν, reassoc_of% (F.ν_inv_naturality s (h.trans h') _ _), CollageProduct.map_comp,
      F.map_invμ_mulHom, F.map_invμ_mulHom, (F.hom W).counit_naturality,
      reassoc_of% (F.map_invμ_mulHom h h' (L'.times s h X Y) (L'.times s h' X' Y'))]
    rw [← cancel_epi ((F.hom W).μ h h' _ _).hom,
      ← cancel_epi ((L'.collage W).mulIso h h'
        (F.ν s h (((F.hom T).invApp i j h).obj X) (((F.hom U).invApp i j h).obj Y))
        (F.ν s h' (((F.hom T).invApp j l h').obj X') (((F.hom U).invApp j l h').obj Y'))).hom,
      Collage.mulIso_hom, ← reassoc_of% (F.ν_comp s h h' _ _ _ _), Iso.hom_inv_id_assoc,
      CollageProduct.map_comp, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
      ← reassoc_of% ((F.hom W).μ_naturality h h' _ _), Iso.hom_inv_id_assoc,
      Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, Category.assoc, Category.assoc,
      F.map_invν, F.map_invν, Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc]
    exact ((L'.prod s).interchange_naturality h h' _ _ _ _).symm
  ν_unit {T U W} s i := by
    change _ ≫ (L.prod s).map le_rfl ((F.hom T).invε i).hom ((F.hom U).invε i).hom ≫
      (F.invν s le_rfl _ _).hom = ((F.hom W).invε i).hom ≫ ((F.hom W).invApp i i le_rfl).map _
    apply ((F.hom W).app i i le_rfl).map_injective
    rw [← cancel_mono ((F.hom W).counitAt le_rfl _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.map_invν, reassoc_of% (F.ν_inv_naturality s le_rfl _ _), CollageProduct.map_comp,
      (F.hom T).map_invε, (F.hom U).map_invε, (F.hom W).counit_naturality,
      reassoc_of% ((F.hom W).map_invε i), ← cancel_epi ((F.hom W).ε i).hom,
      ← reassoc_of% (F.ν_unit s i), Iso.hom_inv_id_assoc, Iso.hom_inv_id_assoc,
      CollageProduct.map_comp, Iso.hom_inv_id, Iso.hom_inv_id, CollageProduct.map_id,
      Category.comp_id]
  oneIso_comp {S} hS {i j l} h h' := by
    change _ ≫ (F.invOne hS (h.trans h')).hom =
      (L.collage S).mulHom h h' (F.invOne hS h).hom (F.invOne hS h').hom ≫
        ((F.hom S).invμ h h' _ _).hom ≫ ((F.hom S).invApp i l (h.trans h')).map _
    apply ((F.hom S).app i l (h.trans h')).map_injective
    rw [← cancel_mono ((F.hom S).counitAt (h.trans h') _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.map_invOne, (F.hom S).counit_naturality,
      reassoc_of% (F.map_invμ_mulHom h h' ((L'.one hS).cell i j h) ((L'.one hS).cell j l h')),
      ← cancel_epi ((F.hom S).μ h h' _ _).hom,
      ← cancel_epi ((L'.collage S).mulIso h h' (F.oneIso hS h) (F.oneIso hS h')).hom,
      Collage.mulIso_hom, ← reassoc_of% (F.oneIso_comp hS h h'), Iso.hom_inv_id, Category.comp_id,
      ← reassoc_of% ((F.hom S).μ_naturality h h' _ _), Iso.hom_inv_id_assoc,
      Collage.mulHom_comp_assoc, Collage.mulHom_comp_assoc, Category.assoc, Category.assoc,
      F.map_invOne, F.map_invOne, Iso.hom_inv_id, Iso.hom_inv_id, Collage.mulHom_id,
      Category.id_comp]
  oneIso_unit {S} hS i := by
    change _ ≫ (F.invOne hS le_rfl).hom =
      ((F.hom S).invε i).hom ≫ ((F.hom S).invApp i i le_rfl).map _
    apply ((F.hom S).app i i le_rfl).map_injective
    rw [← cancel_mono ((F.hom S).counitAt le_rfl _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [F.map_invOne, (F.hom S).counit_naturality, reassoc_of% ((F.hom S).map_invε i),
      ← cancel_epi ((F.hom S).ε i).hom, ← reassoc_of% (F.oneIso_unit hS i), Iso.hom_inv_id,
      Category.comp_id, Iso.hom_inv_id_assoc]
  ν_α {T U V TU UV W} h₁ h₂ h₃ h₄ {i j} h X Y Z := by
    change (L.prod h₂).map h (F.invν h₁ h X Y).hom (𝟙 _) ≫ (F.invν h₂ h _ Z).hom ≫
        ((F.hom W).invApp i j h).map _ =
      (L.α h₁ h₂ h₃ h₄ h (((F.hom T).invApp i j h).obj X) (((F.hom U).invApp i j h).obj Y)
        (((F.hom V).invApp i j h).obj Z)).hom ≫ (L.prod h₄).map h (𝟙 _) (F.invν h₃ h Y Z).hom ≫
        (F.invν h₄ h X _).hom
    apply ((F.hom W).app i j h).map_injective
    rw [← cancel_mono ((F.hom W).counitAt h _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [(F.hom W).counit_naturality, reassoc_of% (F.map_invν h₂ h (L'.times h₁ h X Y) Z),
      reassoc_of% (F.ν_inv_naturality h₂ h _ _), CollageProduct.map_comp_assoc, F.map_invν,
      F.map_invν, reassoc_of% (F.ν_inv_naturality h₄ h _ _), CollageProduct.map_comp, F.map_invν]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← cancel_epi (F.ν h₂ h _ _).hom, Iso.hom_inv_id_assoc,
      ← cancel_epi ((L'.prod h₂).mapIso h (F.ν h₁ h _ _) (Iso.refl _)).hom,
      CollageProduct.mapIso_hom, Iso.refl_hom, CollageProduct.map_comp_assoc,
      Iso.hom_inv_id_assoc, Category.id_comp, L'.α_naturality,
      reassoc_of% (F.ν_α h₁ h₂ h₃ h₄ h _ _ _), Iso.hom_inv_id_assoc, CollageProduct.map_comp,
      Category.id_comp, Iso.hom_inv_id_assoc]
  ν_σ {T U W} h₁ h₂ {i j} h X Y := by
    change (F.invν h₁ h X Y).hom ≫ ((F.hom W).invApp i j h).map _ =
      (L.σ h₁ h₂ h (((F.hom T).invApp i j h).obj X) (((F.hom U).invApp i j h).obj Y)).hom ≫
      (F.invν h₂ h Y X).hom
    apply ((F.hom W).app i j h).map_injective
    rw [← cancel_mono ((F.hom W).counitAt h _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [(F.hom W).counit_naturality, reassoc_of% (F.map_invν h₁ h X Y), F.map_invν,
      ← cancel_epi (F.ν h₁ h _ _).hom, Iso.hom_inv_id_assoc, L'.σ_naturality,
      reassoc_of% (F.ν_σ h₁ h₂ h _ _), Iso.hom_inv_id_assoc]
  ν_υ {E S} hE h₁ {i j} h X := by
    change (L.prod h₁).map h (F.invOne hE h).hom (𝟙 _) ≫ (F.invν h₁ h _ X).hom ≫
      ((F.hom S).invApp i j h).map _ = (L.υ hE h₁ h (((F.hom S).invApp i j h).obj X)).hom
    apply ((F.hom S).app i j h).map_injective
    rw [← cancel_mono ((F.hom S).counitAt h _).hom]
    simp only [Functor.map_comp, Category.assoc]
    rw [(F.hom S).counit_naturality, reassoc_of% (F.map_invν h₁ h ((L'.one hE).cell i j h) X),
      reassoc_of% (F.ν_inv_naturality h₁ h _ _), CollageProduct.map_comp_assoc, F.map_invOne,
      CategoryTheory.Functor.map_id, Category.id_comp, ← cancel_epi (F.ν h₁ h _ _).hom,
      Iso.hom_inv_id_assoc,
      ← cancel_epi ((L'.prod h₁).mapIso h (F.oneIso hE h) (Iso.refl _)).hom,
      CollageProduct.mapIso_hom, Iso.refl_hom, CollageProduct.map_comp_assoc, Iso.hom_inv_id,
      Category.id_comp, L'.υ_naturality, reassoc_of% (F.ν_υ hE h₁ h _)]

/-- The inverse composed after the morphism is isomorphic to the identity. -/
def compInverse : F.comp F.inverse ≅ LevelHom.id L :=
  isoMk
    { app := fun S ↦ (F.hom S).compInverse.hom
      ν_comm := fun {T U W} s {i j} h X Y ↦ by
        change ((F.invν s h _ _).hom ≫ ((F.hom W).invApp i j h).map (F.ν s h X Y).hom) ≫
          ((F.hom W).app i j h).asEquivalence.unitIso.inv.app _ =
          (L.prod s).map h (((F.hom T).app i j h).asEquivalence.unitIso.inv.app X)
            (((F.hom U).app i j h).asEquivalence.unitIso.inv.app Y) ≫ 𝟙 _
        have hu : ∀ (S : Fin m → Bool) (Z : (L.collage S).Cell i j h),
            ((F.hom S).app i j h).map (((F.hom S).app i j h).asEquivalence.unitIso.inv.app Z) =
              ((F.hom S).counitAt h (((F.hom S).app i j h).obj Z)).hom :=
          fun S Z ↦ (((F.hom S).app i j h).asEquivalence.counit_app_functor Z).symm
        apply ((F.hom W).app i j h).map_injective
        simp only [Category.comp_id]
        erw [Functor.map_comp, Functor.map_comp, hu, Category.assoc, (F.hom W).counit_naturality,
          reassoc_of% (F.map_invν s h _ _)]
        rw [← cancel_epi (F.ν s h _ _).hom, Iso.hom_inv_id_assoc, ← hu, ← hu]
        exact F.ν_naturality s h _ _
      oneIso_comm := fun {S} hS {i j} h ↦ by
        change ((F.invOne hS h).hom ≫ ((F.hom S).invApp i j h).map (F.oneIso hS h).hom) ≫
          ((F.hom S).app i j h).asEquivalence.unitIso.inv.app _ = 𝟙 _
        apply ((F.hom S).app i j h).map_injective
        erw [Functor.map_comp, Functor.map_comp,
          ← ((F.hom S).app i j h).asEquivalence.counit_app_functor, Category.assoc,
          (F.hom S).counit_naturality, reassoc_of% (F.map_invOne hS h), Iso.inv_hom_id,
          CategoryTheory.Functor.map_id] }
    fun S ↦ (F.hom S).compInverse.isIso_hom

/-- The inverse composed before the morphism is isomorphic to the identity. -/
def inverseComp : F.inverse.comp F ≅ LevelHom.id L' :=
  isoMk
    { app := fun S ↦ (F.hom S).inverseComp.hom
      ν_comm := fun {T U W} s {i j} h X Y ↦ by
        change ((F.ν s h _ _).hom ≫ ((F.hom W).app i j h).map (F.invν s h X Y).hom) ≫
          ((F.hom W).counitAt h _).hom =
          (L'.prod s).map h ((F.hom T).counitAt h X).hom ((F.hom U).counitAt h Y).hom ≫ 𝟙 _
        rw [Category.assoc, F.map_invν, Iso.hom_inv_id_assoc, Category.comp_id]
      oneIso_comm := fun {S} hS {i j} h ↦ by
        change ((F.oneIso hS h).hom ≫ ((F.hom S).app i j h).map (F.invOne hS h).hom) ≫
          ((F.hom S).counitAt h _).hom = 𝟙 _
        rw [Category.assoc, F.map_invOne, Iso.hom_inv_id] }
    fun S ↦ (F.hom S).inverseComp.isIso_hom

end LevelHom

end BraidedDualizability.TensModel

end
