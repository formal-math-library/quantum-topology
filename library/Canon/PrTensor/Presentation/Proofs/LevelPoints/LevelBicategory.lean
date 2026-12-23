import Canon.PrTensor.Presentation.Proofs.Model.LevelStringOps
import Mathlib.CategoryTheory.Bicategory.Functor.StrictlyUnitary

/-!
# The bicategory of level diagrams

The level diagrams with given colours and indices, their morphisms and the icons form a bicategory.
The restriction along maps of subsets and of indices is a strict functor.

## Main definitions

* `BraidedDualizability.TensModel.LevelData.restriction`: the restriction.
-/

universe u

noncomputable section

open CategoryTheory Bicategory

namespace BraidedDualizability.TensModel

open LevelHom (hcomp hom_ext_cell)
open LevelHom.Icon (cellApp)

variable {k : Type u} [Field k] {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

section

variable {L L' L'' : LevelData k m P}

/-- The component of an icon composed with a morphism on the left. -/
theorem cellApp_hcomp_left (F : LevelHom L L') {G G' : LevelHom L' L''} (η : G ⟶ G')
    (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h) :
    cellApp (hcomp (𝟙 F) η) S h X = cellApp η S h (((F.hom S).app i j h).obj X) :=
  (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

/-- The component of an icon composed with a morphism on the right. -/
theorem cellApp_hcomp_right {F F' : LevelHom L L'} (η : F ⟶ F') (G : LevelHom L' L'')
    (S : Fin m → Bool) {i j : P} (h : i ≤ j) (X : (L.collage S).Cell i j h) :
    cellApp (hcomp η (𝟙 G)) S h X = ((G.hom S).app i j h).map (cellApp η S h X) :=
  Category.id_comp _

end

/-- The bicategory of level diagrams, morphisms and icons. -/
instance LevelData.bicategory : Bicategory (LevelData k m P) where
  Hom := LevelHom
  id := LevelHom.id
  comp := LevelHom.comp
  homCategory _ _ := inferInstance
  whiskerLeft F _ _ η := hcomp (𝟙 F) η
  whiskerRight η H := hcomp η (𝟙 H)
  associator := LevelHom.assocIso
  leftUnitor := LevelHom.idCompIso
  rightUnitor := LevelHom.compIdIso
  whiskerLeft_id F G := LevelHom.hcomp_id F G
  whiskerLeft_comp F _ _ _ η θ := (congrArg (fun t => hcomp t (η ≫ θ))
    (Category.comp_id (𝟙 F)).symm).trans (LevelHom.hcomp_comp _ _ _ _).symm
  id_whiskerLeft η := hom_ext_cell fun S _ _ h X => (cellApp_hcomp_left _ η S h X).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  comp_whiskerLeft F G _ _ η := hom_ext_cell fun S _ _ h X =>
    (cellApp_hcomp_left _ η S h X).trans (((Category.id_comp _).trans (Category.comp_id _)).trans
      ((cellApp_hcomp_left F (hcomp (𝟙 G) η) S h X).trans (cellApp_hcomp_left G η S h _))).symm
  id_whiskerRight F G := LevelHom.hcomp_id F G
  comp_whiskerRight η θ H := (congrArg (fun t => hcomp (η ≫ θ) t)
    (Category.comp_id (𝟙 H)).symm).trans (LevelHom.hcomp_comp _ _ _ _).symm
  whiskerRight_id η := hom_ext_cell fun S _ _ h X => (cellApp_hcomp_right η _ S h X).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm
  whiskerRight_comp η G H := hom_ext_cell fun S i j h X =>
    (cellApp_hcomp_right η _ S h X).trans (((Category.id_comp _).trans (Category.comp_id _)).trans
      ((cellApp_hcomp_right (hcomp η (𝟙 G)) H S h X).trans
        (congrArg ((H.hom S).app i j h).map (cellApp_hcomp_right η G S h X)))).symm
  whisker_assoc F _ _ η H := hom_ext_cell fun S i j h X =>
    ((cellApp_hcomp_right (hcomp (𝟙 F) η) H S h X).trans
      (congrArg ((H.hom S).app i j h).map (cellApp_hcomp_left F η S h X))).trans
        (((Category.id_comp _).trans (Category.comp_id _)).trans
          ((cellApp_hcomp_left F (hcomp η (𝟙 H)) S h X).trans
            (cellApp_hcomp_right η H S h _))).symm
  whisker_exchange η θ := (LevelHom.hcomp_comp _ _ _ _).trans
    ((congrArg₂ hcomp ((Category.id_comp η).trans (Category.comp_id η).symm)
      ((Category.comp_id θ).trans (Category.id_comp θ).symm)).trans
        (LevelHom.hcomp_comp _ _ _ _).symm)
  pentagon F G H I := hom_ext_cell fun S _ _ h X =>
    (congrArg₂ (fun a b => a ≫ 𝟙 _ ≫ b)
      ((cellApp_hcomp_right (LevelHom.assocIso F G H).hom I S h X).trans
        (CategoryTheory.Functor.map_id _ _))
      (cellApp_hcomp_left F (LevelHom.assocIso G H I).hom S h X)).trans (Category.id_comp _)
  triangle F G := hom_ext_cell fun S _ _ h X => (Category.id_comp _).trans
    ((cellApp_hcomp_left F (LevelHom.idCompIso G).hom S h X).trans
      ((cellApp_hcomp_right (LevelHom.compIdIso F).hom G S h X).trans
        (CategoryTheory.Functor.map_id _ _)).symm)

/-- The restriction of level diagrams along maps of subsets and of indices. -/
def LevelData.restriction (φ : ColourMap m' m) (f : Q →o P) :
    StrictlyUnitaryPseudofunctor (LevelData k m P) (LevelData k m' Q) :=
  StrictlyUnitaryPseudofunctor.mk'
    { obj := fun L => L.pullback φ f
      map := fun F => F.pullback φ f
      map_id := fun _ => rfl
      map₂ := fun η => (LevelHom.pullbackFunctor φ f).map η
      map₂_id := fun _ => rfl
      map₂_comp := fun _ _ => rfl
      mapComp := fun _ _ => Iso.refl _
      map₂_whisker_left := fun _ _ _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_whisker_right := fun _ _ => ((Category.id_comp _).trans (Category.comp_id _)).symm
      map₂_left_unitor := fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_right_unitor := fun _ => ((Category.id_comp _).trans (Category.id_comp _)).symm
      map₂_associator := fun F G H => by
        have h {A B C D : LevelData k m' Q} (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) :
            (α_ f g h).hom = 𝟙 _ ≫ 𝟙 (f ≫ g) ▷ h ≫ (α_ f g h).hom ≫ f ◁ 𝟙 (g ≫ h) ≫ 𝟙 _ := by
          simp
        exact h (F.pullback φ f) (G.pullback φ f) (H.pullback φ f) }

end BraidedDualizability.TensModel
