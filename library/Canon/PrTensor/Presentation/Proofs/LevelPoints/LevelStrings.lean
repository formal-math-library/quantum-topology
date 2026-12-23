import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.StringSimplices
import Canon.PrTensor.Presentation.Proofs.LevelPoints.LevelBicategory

/-!
# Strings of level diagrams in the bicategory of level diagrams

The strings of level diagrams are strings in the bicategory of level diagrams, compatibly with
restriction.

## Main definitions and results

* `BraidedDualizability.TensModel.LevelString.core`: the strings in the bicategory.
* `BraidedDualizability.TensModel.LevelString.isRestriction_pullbackFunctor`: their restriction.
-/

universe u

noncomputable section

open CategoryTheory Bicategory ComparisonTheorems.TCPresentation

namespace BraidedDualizability.TensModel.LevelString

open LevelHom (hom_ext_cell)

variable {k : Type u} [Field k] {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q]
  {R R' : Type} [Preorder R] [Preorder R']

/-- The strings of level diagrams with given vertices, as strings in the bicategory of level
diagrams. -/
def core (V : R → LevelData k m P) : StringCore (LevelString V) V where
  map h :=
    { obj := fun x => x.map h
      map := fun η => η.app h }
  one β x := x.idIso β
  comp h h' x := x.compIso h h'
  one_naturality β _ _ η := η.idIso_comm β
  comp_naturality h h' x y η := by
    refine Eq.trans (congrArg (· ≫ _) ?_) (η.compIso_comm h h').symm
    refine (LevelHom.hcomp_comp _ _ _ _).trans ?_
    rw [Category.comp_id, Category.id_comp]
  one_comp h x := hom_ext_cell fun S i j e X =>
    (congrArg (· ≫ _) (cellApp_hcomp_right (x.idIso _).hom (x.map h) S e X)).trans
      (x.id_comp h S e X)
  comp_one h x := hom_ext_cell fun S i j e X =>
    (congrArg (· ≫ _) (cellApp_hcomp_left (x.map h) (x.idIso _).hom S e X)).trans
      (x.comp_id h S e X)
  assoc h₁ h₂ h₃ x := hom_ext_cell fun S i j e X =>
    (congrArg (· ≫ _) (cellApp_hcomp_right (x.compIso h₁ h₂).hom (x.map h₃) S e X)).trans
      ((x.assoc h₁ h₂ h₃ S e X).trans ((Category.id_comp _).trans
        (congrArg (· ≫ _) (cellApp_hcomp_left (x.map h₁) (x.compIso h₂ h₃).hom S e X))).symm)

/-- The restriction of strings of level diagrams is the restriction in the bicategory. -/
theorem isRestriction_pullbackFunctor (V : R → LevelData k m P) (φ : ColourMap m' m) (f : Q →o P)
    (g : R' →o R) : (core V).IsRestriction (LevelData.restriction φ f) g
      (core fun β => (V (g β)).pullback φ f) (pullbackFunctor φ f g) where
  map_eq _ := rfl
  comp_heq _ _ _ := heq_of_eq (Iso.ext (Category.id_comp _).symm)

end BraidedDualizability.TensModel.LevelString
