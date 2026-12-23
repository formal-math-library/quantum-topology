import Canon.PrTensor.Presentation.Proofs.Model.CollageHom
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# A product of collages after two morphisms

Morphisms into the two sources of a product of collages give a product out of their own sources.
A comparison of products along three morphisms is then a comparison of two products between the
same three collages.

## Main definitions

* `BraidedDualizability.TensModel.CollageProduct.precomp`: the composite product.
-/

noncomputable section

open CategoryTheory
open Canon

namespace BraidedDualizability.TensModel.CollageProduct

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A A' B B' C : Collage k P}
  (Φ : CollageProduct A' B' C) (F : CollageHom A A') (G : CollageHom B B')

/-- A product after morphisms of collages on two morphisms. -/
theorem bimap_precomp {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    bimap (F.app i j h ⋙ Φ.functor i j h ⋙ (Functor.whiskeringLeft _ _ _).obj (G.app i j h))
        f g = Φ.map h ((F.app i j h).map f) ((G.app i j h).map g) :=
  rfl

/-- A product after morphisms of collages into its two sources. -/
def precomp : CollageProduct A B C where
  functor i j h :=
    F.app i j h ⋙ Φ.functor i j h ⋙ (Functor.whiskeringLeft _ _ _).obj (G.app i j h)
  cocontinuous_left i j h X :=
    (G.cocontinuous i j h).comp (Φ.cocontinuous_left i j h ((F.app i j h).obj X))
  cocontinuous_right i j h Y :=
    ((F.cocontinuous i j h).comp
      (Φ.cocontinuous_right i j h ((G.app i j h).obj Y))).of_iso (Iso.refl _)
  interchange {i j l} h h' X Y X' Y' :=
    Φ.interchange h h' ((F.app i j h).obj X) ((G.app i j h).obj Y) ((F.app j l h').obj X')
        ((G.app j l h').obj Y') ≪≫ Φ.mapIso (h.trans h') (F.μ h h' X X') (G.μ h h' Y Y')
  unitIso i := Φ.unitIso i ≪≫ Φ.mapIso le_rfl (F.ε i) (G.ε i)
  interchange_naturality {i j l} h h' {X₁ X₂} f {Y₁ Y₂} g {X₁' X₂'} f' {Y₁' Y₂'} g' := by
    rw [bimap_precomp, bimap_precomp, bimap_precomp]
    simp only [Iso.trans_hom, mapIso_hom, Category.assoc, map_comp]
    rw [← F.μ_naturality h h' f f', ← G.μ_naturality h h' g g', ← map_comp]
    exact (reassoc_of% (Φ.interchange_naturality h h' _ _ _ _)) _
  interchange_assoc {i j l p} h h' h'' X Y X' Y' X'' Y'' := by
    rw [bimap_precomp]
    simp only [Iso.trans_hom, mapIso_hom, Category.assoc, Collage.mulRight_comp_assoc,
      Collage.mulLeft_comp_assoc]
    have nr := Φ.interchange_naturality (h.trans h') h'' (F.μ h h' X X').hom (G.μ h h' Y Y').hom
      (𝟙 ((F.app l p h'').obj X'')) (𝟙 ((G.app l p h'').obj Y''))
    have nl := Φ.interchange_naturality h (h'.trans h'') (𝟙 ((F.app i j h).obj X))
      (𝟙 ((G.app i j h).obj Y)) (F.μ h' h'' X' X'').hom (G.μ h' h'' Y' Y'').hom
    have eA := Φ.interchange_assoc h h' h'' ((F.app i j h).obj X) ((G.app i j h).obj Y)
      ((F.app j l h').obj X') ((G.app j l h').obj Y') ((F.app l p h'').obj X'')
      ((G.app l p h'').obj Y'')
    simp only [bimap_id, Collage.mulHom_id_right, Collage.mulHom_id_left] at nr nl
    change _ ≫ C.mulRight (h.trans h') h'' (Φ.map _ _ _) _ ≫ _ =
      _ ≫ _ ≫ C.mulLeft h (h'.trans h'') _ (Φ.map _ _ _) ≫ _
    erw [reassoc_of% nr, reassoc_of% nl]
    erw [← reassoc_of% eA]
    change _ ≫ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ =
      _ ≫ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _
    simp only [map_comp]
    exact congrArg₂ (fun a b ↦ _ ≫ _ ≫ Φ.map _ a b) (F.μ_assoc h h' h'' X X' X'')
      (G.μ_assoc h h' h'' Y Y' Y'')
  interchange_lu {i j} h X Y := by
    rw [bimap_precomp]
    simp only [Iso.trans_hom, mapIso_hom, Category.assoc, Collage.mulRight_comp_assoc]
    have nr := Φ.interchange_naturality le_rfl h (F.ε i).hom (G.ε i).hom
      (𝟙 ((F.app i j h).obj X)) (𝟙 ((G.app i j h).obj Y))
    simp only [bimap_id, Collage.mulHom_id_right] at nr
    change _ ≫ C.mulRight le_rfl h (Φ.map _ _ _) _ ≫ _ = _
    erw [reassoc_of% nr]
    change _ ≫ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ = _
    simp only [map_comp]
    refine Eq.trans ?_ (Φ.interchange_lu h ((F.app i j h).obj X) ((G.app i j h).obj Y))
    exact congrArg₂ (fun a b ↦ _ ≫ _ ≫ Φ.map _ a b) (F.μ_lu h X) (G.μ_lu h Y)
  interchange_ru {i j} h X Y := by
    rw [bimap_precomp]
    simp only [Iso.trans_hom, mapIso_hom, Category.assoc, Collage.mulLeft_comp_assoc]
    have nl := Φ.interchange_naturality h le_rfl (𝟙 ((F.app i j h).obj X))
      (𝟙 ((G.app i j h).obj Y)) (F.ε j).hom (G.ε j).hom
    simp only [bimap_id, Collage.mulHom_id_left] at nl
    change _ ≫ C.mulLeft h le_rfl _ (Φ.map _ _ _) ≫ _ = _
    erw [reassoc_of% nl]
    change _ ≫ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ ≫ Φ.map _ _ _ = _
    simp only [map_comp]
    refine Eq.trans ?_ (Φ.interchange_ru h ((F.app i j h).obj X) ((G.app i j h).obj Y))
    exact congrArg₂ (fun a b ↦ _ ≫ _ ≫ Φ.map _ a b) (F.μ_ru h X) (G.μ_ru h Y)

end BraidedDualizability.TensModel.CollageProduct

end
