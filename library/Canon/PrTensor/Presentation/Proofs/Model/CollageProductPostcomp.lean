import Canon.PrTensor.Presentation.Proofs.Model.ProductEquivalence
import Canon.PrTensor.Presentation.Proofs.Model.CollageHom
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Composing a product of collages with a morphism

A morphism out of the target of a product of collages gives a product into its own target; it
remains a Deligne–Kelly product where the morphism is an equivalence.

## Main definitions

* `BraidedDualizability.TensModel.CollageProduct.postcomp`: the composite product.
-/

noncomputable section

open CategoryTheory

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {P : Type} [Preorder P] {A B C C' : Collage k P}

namespace CollageProduct

variable (Φ : CollageProduct A B C) (G : CollageHom C C')

/-- The bifunctors of a product followed by a morphism of collages act by its functors. -/
theorem bimap_whiskeringRight {i j : P} (h : i ≤ j) {X X' : A.Cell i j h} (f : X ⟶ X')
    {Y Y' : B.Cell i j h} (g : Y ⟶ Y') :
    bimap (Φ.functor i j h ⋙ (Functor.whiskeringRight _ _ _).obj (G.app i j h)) f g =
      (G.app i j h).map (Φ.map h f g) :=
  ((G.app i j h).map_comp _ _).symm

/-- A product followed by a morphism of collages. -/
def postcomp : CollageProduct A B C' where
  functor i j h := Φ.functor i j h ⋙ (Functor.whiskeringRight _ _ _).obj (G.app i j h)
  cocontinuous_left i j h X :=
    (Φ.cocontinuous_left i j h X).comp (G.cocontinuous i j h)
  cocontinuous_right i j h Y :=
    ((Φ.cocontinuous_right i j h Y).comp (G.cocontinuous i j h)).of_iso (Iso.refl _)
  interchange {i j l} h h' X Y X' Y' :=
    G.μ h h' (Φ.obj h X Y) (Φ.obj h' X' Y') ≪≫
      (G.app i l (h.trans h')).mapIso (Φ.interchange h h' X Y X' Y')
  unitIso i := G.ε i ≪≫ (G.app i i le_rfl).mapIso (Φ.unitIso i)
  interchange_naturality {i j l} h h' {X₁ X₂} f {Y₁ Y₂} g {X₁' X₂'} f' {Y₁' Y₂'} g' := by
    rw [bimap_whiskeringRight, bimap_whiskeringRight, bimap_whiskeringRight]
    simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp]
    rw [← Φ.interchange_naturality, Functor.map_comp]
    exact (reassoc_of% G.μ_naturality h h' (Φ.map h f g) (Φ.map h' f' g')) _
  interchange_assoc {i j l p} h h' h'' X Y X' Y' X'' Y'' := by
    rw [bimap_whiskeringRight]
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, Functor.map_comp, Collage.mulRight_comp_assoc]
    rw [reassoc_of% G.μ_naturality_left (h.trans h') h'' (Φ.interchange h h' X Y X' Y').hom,
      ← Functor.map_comp, ← Functor.map_comp, Φ.interchange_assoc]
    simp only [Functor.map_comp]
    rw [reassoc_of%
      G.μ_naturality_right h (h'.trans h'') _ (Φ.interchange h' h'' X' Y' X'' Y'').hom]
    exact (reassoc_of% G.μ_assoc h h' h'' (Φ.obj h X Y) (Φ.obj h' X' Y')
      (Φ.obj h'' X'' Y'')) _
  interchange_lu {i j} h X Y := by
    rw [bimap_whiskeringRight]
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, Collage.mulRight_comp_assoc]
    rw [reassoc_of% G.μ_naturality_left le_rfl h (Φ.unitIso i).hom, ← Functor.map_comp,
      ← Functor.map_comp, Φ.interchange_lu]
    exact G.μ_lu h (Φ.obj h X Y)
  interchange_ru {i j} h X Y := by
    rw [bimap_whiskeringRight]
    simp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Iso.trans_hom, Functor.mapIso_hom,
      Category.assoc, Functor.map_comp]
    rw [reassoc_of% G.μ_naturality_right h le_rfl _ (Φ.unitIso j).hom, ← Functor.map_comp,
      ← Functor.map_comp, Φ.interchange_ru]
    exact G.μ_ru h (Φ.obj h X Y)

/-- A Deligne product followed by an equivalence of collages is a Deligne product. -/
theorem isDeligneProduct_postcomp {i j : P} {h : i ≤ j}
    (hΦ : IsDeligneKellyProduct k (Φ.functor i j h)) (hG : (G.app i j h).IsEquivalence) :
    IsDeligneKellyProduct k ((Φ.postcomp G).functor i j h) :=
  isDeligneKellyProduct_comp_equivalence hΦ (G.app i j h) (G.cocontinuous i j h)

end CollageProduct

end BraidedDualizability.TensModel

end
