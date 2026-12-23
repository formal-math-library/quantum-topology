import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.StringSimplices
import Canon.PrTensor.Presentation.Proofs.GridPoints.GridBicategory
import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridString

/-!
# Strings of grids in the bicategory of grids

The strings of grids are strings in the bicategory of grids, compatibly with restriction.

## Main definitions and results

* `BraidedDualizability.BrTensModel.GridData.restriction`: the restriction of grids.
* `BraidedDualizability.BrTensModel.GridString.core`: the strings in the bicategory.
* `BraidedDualizability.BrTensModel.GridString.isRestriction_pullbackFunctor`: their restriction.
-/

universe u

noncomputable section

open CategoryTheory Bicategory ComparisonTheorems.TCPresentation

namespace BraidedDualizability.BrTensModel

open TensModel

variable {k : Type u} [Field k] {m m' : ℕ} {P Q P' Q' : Type} [Preorder P] [Preorder Q]
  [Preorder P'] [Preorder Q'] {R R' : Type} [Preorder R] [Preorder R']

/-- The restriction of grids along maps of subsets and of indices. -/
def GridData.restriction (φ : ColourMap m' m) (f : P' →o P) (e : Q' →o Q) :
    StrictPseudofunctor (GridData k m P Q) (GridData k m' P' Q') := .mk''
  { obj L := L.pullback φ f e
    map F := F.pullback φ f e
    map₂ η := (GridHom.pullbackFunctor φ f e).map η
    map₂_id _ := rfl
    map₂_comp _ _ := rfl
    map_id _ := rfl
    map_comp F G := GridHom.comp_pullback F G φ f e
    map₂_whisker_left F G H η :=
      (conj_eqToHom_iff_heq _ _ _ (GridHom.comp_pullback F H φ f e)).2
        (GridHom.icon_heq rfl rfl (heq_of_eq (GridHom.comp_pullback F G φ f e))
          (heq_of_eq (GridHom.comp_pullback F H φ f e))
          fun _ _ _ _ _ _ _ _ _ h => by cases h; exact HEq.rfl)
    map₂_whisker_right {_ _ _ F G} η H :=
      (conj_eqToHom_iff_heq _ _ _ (GridHom.comp_pullback G H φ f e)).2
        (GridHom.icon_heq rfl rfl (heq_of_eq (GridHom.comp_pullback F H φ f e))
          (heq_of_eq (GridHom.comp_pullback G H φ f e))
          fun _ _ _ _ _ _ _ _ _ h => by cases h; exact HEq.rfl) }

namespace GridHom

variable {L L' L'' : GridData k m P Q}

/-- The component of an icon composed with a morphism on the left. -/
theorem cellApp_hcomp_left (F : GridHom L L') {G G' : GridHom L' L''} (η : G ⟶ G')
    (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : (L.plane S).Cell i j h p q g) :
    Icon.cellApp (hcomp (𝟙 F) η) S g h X = Icon.cellApp η S g h ((F.box S g h).obj X) :=
  (congrArg (_ ≫ ·) ((G'.box S g h).map_id _)).trans (Category.comp_id _)

/-- The component of an icon composed with a morphism on the right. -/
theorem cellApp_hcomp_right {F F' : GridHom L L'} (η : F ⟶ F') (G : GridHom L' L'')
    (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
    (X : (L.plane S).Cell i j h p q g) :
    Icon.cellApp (hcomp η (𝟙 G)) S g h X = (G.box S g h).map (Icon.cellApp η S g h X) :=
  Category.id_comp _

end GridHom

namespace GridString

open GridHom (hom_ext_cell cellApp_hcomp_left cellApp_hcomp_right)

/-- The strings of grids with given vertices, as strings in the bicategory of grids. -/
def core (V : R → GridData k m P Q) : StringCore (GridString V) V where
  map h :=
    { obj := fun x => x.map h
      map := fun η => η.app h }
  one β x := x.idIso β
  comp h h' x := x.compIso h h'
  one_naturality β _ _ η := η.idIso_comm β
  comp_naturality h h' x y η := by
    refine Eq.trans (congrArg (· ≫ _) ?_) (η.compIso_comm h h').symm
    refine (GridHom.hcomp_comp _ _ _ _).trans ?_
    rw [Category.comp_id, Category.id_comp]
  one_comp h x := hom_ext_cell fun S _ _ g _ _ e X =>
    (congrArg (· ≫ _) (cellApp_hcomp_right (x.idIso _).hom (x.map h) S g e X)).trans
      (x.id_comp h S g e X)
  comp_one h x := hom_ext_cell fun S _ _ g _ _ e X =>
    (congrArg (· ≫ _) (cellApp_hcomp_left (x.map h) (x.idIso _).hom S g e X)).trans
      (x.comp_id h S g e X)
  assoc h₁ h₂ h₃ x := hom_ext_cell fun S _ _ g _ _ e X =>
    (congrArg (· ≫ _) (cellApp_hcomp_right (x.compIso h₁ h₂).hom (x.map h₃) S g e X)).trans
      ((x.assoc h₁ h₂ h₃ S g e X).trans ((Category.id_comp _).trans
        (congrArg (· ≫ _) (cellApp_hcomp_left (x.map h₁) (x.compIso h₂ h₃).hom S g e X))).symm)

/-- The restriction of strings of grids is the restriction in the bicategory. -/
theorem isRestriction_pullbackFunctor (V : R → GridData k m P Q) (φ : ColourMap m' m)
    (f : P' →o P) (e : Q' →o Q) (r : R' →o R) : (core V).IsRestriction
      (GridData.restriction φ f e).toStrictlyUnitaryPseudofunctor r
        (core fun β => (V (r β)).pullback φ f e) (pullbackFunctor φ f e r) where
  map_eq _ := rfl
  comp_heq h h' x := heq_of_eq (Iso.ext (eq_of_heq (eqToHom_comp_heq _
    (GridHom.comp_pullback (x.map (r.monotone h)) (x.map (r.monotone h')) φ f e).symm).symm))

end GridString

end BraidedDualizability.BrTensModel
