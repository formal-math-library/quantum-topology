import Canon.PrTensor.Presentation.Proofs.Model4.Core.GridPullbackId
import Mathlib.CategoryTheory.Bicategory.Strict.Basic

/-!
# The bicategory of grids

Grids on the same preorders and the same points form a bicategory with morphisms of grids as 1-cells
and icons as 2-cells.  Its associators and unitors have identities as their components.

## Main definitions

* `BraidedDualizability.BrTensModel.GridData.bicategory`: the bicategory.
-/

universe u

noncomputable section

open CategoryTheory Bicategory

namespace BraidedDualizability.BrTensModel

variable {k : Type u} [Field k] {m : ℕ} {P Q : Type} [Preorder P] [Preorder Q]

namespace GridHom

variable {L L' L'' L₃ : GridData k m P Q}

/-- The identity morphism is a unit on the left. -/
theorem id_comp (F : GridHom L L') : (GridHom.id L).comp F = F :=
  ext_of_comparisons (funext fun _ => PlaneHom.id_comp _)
    (fun _ _ _ _ _ _ _ _ _ => heq_of_eq (Iso.ext
      ((congrArg (_ ≫ ·) ((F.box _ _ _).map_id _)).trans (Category.comp_id _))))
    fun _ _ _ _ _ _ _ => heq_of_eq (Iso.ext
      ((congrArg (_ ≫ ·) ((F.box _ _ _).map_id _)).trans (Category.comp_id _)))

/-- The identity morphism is a unit on the right. -/
theorem comp_id (F : GridHom L L') : F.comp (GridHom.id L') = F :=
  ext_of_comparisons (funext fun _ => PlaneHom.comp_id _)
    (fun _ _ _ _ _ _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _)))
    fun _ _ _ _ _ _ _ => heq_of_eq (Iso.ext (Category.id_comp _))

/-- Composition of morphisms is associative. -/
theorem comp_assoc (F : GridHom L L') (G : GridHom L' L'') (H : GridHom L'' L₃) :
    (F.comp G).comp H = F.comp (G.comp H) :=
  ext_of_comparisons (funext fun _ => PlaneHom.comp_assoc _ _ _)
    (fun _ _ _ _ _ _ _ _ _ => heq_of_eq (Iso.ext
      ((congrArg (_ ≫ ·) ((H.box _ _ _).map_comp _ _)).trans (Category.assoc _ _ _).symm)))
    fun _ _ _ _ _ _ _ => heq_of_eq (Iso.ext
      ((congrArg (_ ≫ ·) ((H.box _ _ _).map_comp _ _)).trans (Category.assoc _ _ _).symm))

end GridHom

namespace GridData

/-- The bicategory of grids, morphisms of grids and icons. -/
instance bicategory : Bicategory (GridData k m P Q) where
  Hom := GridHom
  id := GridHom.id
  comp := GridHom.comp
  homCategory _ _ := GridHom.category
  whiskerLeft F _ _ η := GridHom.hcomp (𝟙 F) η
  whiskerRight η G := GridHom.hcomp η (𝟙 G)
  associator := GridHom.assocIso
  leftUnitor := GridHom.idCompIso
  rightUnitor := GridHom.compIdIso
  whiskerLeft_id F G := GridHom.hcomp_id F G
  whiskerLeft_comp F _ _ _ η θ := by
    rw [GridHom.hcomp_comp, Category.comp_id]
  id_whiskerLeft {_ _ _ F} η := GridHom.hom_ext_cell fun S _ _ g _ _ h X => by
    change GridHom.Icon.cellApp η S g h X ≫ (F.box S g h).map (𝟙 X) =
      𝟙 _ ≫ GridHom.Icon.cellApp η S g h X ≫ 𝟙 _
    rw [(F.box S g h).map_id, Category.id_comp]
  comp_whiskerLeft F G _ H η := GridHom.hom_ext_cell fun S _ _ g _ _ h X => by
    change GridHom.Icon.cellApp η S g h ((G.box S g h).obj ((F.box S g h).obj X)) ≫
        (H.box S g h).map (𝟙 _) =
      𝟙 _ ≫ ((GridHom.Icon.cellApp η S g h ((G.box S g h).obj ((F.box S g h).obj X)) ≫
        (H.box S g h).map (𝟙 _)) ≫ (H.box S g h).map ((G.box S g h).map (𝟙 _))) ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  id_whiskerRight F G := GridHom.hcomp_id F G
  comp_whiskerRight η θ F := by
    rw [GridHom.hcomp_comp, Category.comp_id]
  whiskerRight_id {_ _ F G} η := GridHom.hom_ext_cell fun S _ _ g _ _ h X => by
    change 𝟙 _ ≫ GridHom.Icon.cellApp η S g h X = 𝟙 _ ≫ GridHom.Icon.cellApp η S g h X ≫ 𝟙 _
    rw [Category.comp_id]
  whiskerRight_comp η G H := GridHom.hom_ext_cell fun S _ _ g _ _ h X => by
    change 𝟙 _ ≫ (H.box S g h).map ((G.box S g h).map (GridHom.Icon.cellApp η S g h X)) =
      𝟙 _ ≫ (𝟙 _ ≫ (H.box S g h).map (𝟙 _ ≫ (G.box S g h).map
        (GridHom.Icon.cellApp η S g h X))) ≫ 𝟙 _
    simp only [Category.id_comp, Category.comp_id]
  whisker_assoc F _ G η H := GridHom.hom_ext_cell fun S _ _ g _ _ h X => by
    change 𝟙 _ ≫ (H.box S g h).map (GridHom.Icon.cellApp η S g h ((F.box S g h).obj X) ≫
        (G.box S g h).map (𝟙 _)) =
      𝟙 _ ≫ ((𝟙 _ ≫ (H.box S g h).map (GridHom.Icon.cellApp η S g h ((F.box S g h).obj X))) ≫
        (H.box S g h).map ((G.box S g h).map (𝟙 _))) ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  whisker_exchange η θ := by
    rw [GridHom.hcomp_comp, GridHom.hcomp_comp, Category.id_comp, Category.comp_id,
      Category.id_comp, Category.comp_id]
  pentagon F G H K := GridHom.hom_ext_cell fun S _ _ g _ _ h X => by
    change (𝟙 _ ≫ (K.box S g h).map (𝟙 _)) ≫ 𝟙 _ ≫ 𝟙 _ ≫
      (K.box S g h).map ((H.box S g h).map ((G.box S g h).map (𝟙 _))) = 𝟙 _ ≫ 𝟙 _
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]
  triangle F G := GridHom.hom_ext_cell fun S _ _ g _ _ h X => by
    change 𝟙 _ ≫ 𝟙 _ ≫ (G.box S g h).map (𝟙 _) = 𝟙 _ ≫ (G.box S g h).map (𝟙 _)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id]

/-- An icon between equal morphisms of grids whose components are identities is an identity. -/
theorem eq_eqToHom {L L' : GridData k m P Q} {F G : GridHom L L'} (e : F = G) {η : F ⟶ G}
    (w : ∀ (S : Fin m → Bool) {p q : Q} (g : p ≤ q) {i j : P} (h : i ≤ j)
      (X : (L.plane S).Cell i j h p q g),
      GridHom.Icon.cellApp η S g h X ≍ 𝟙 ((F.box S g h).obj X)) : η = eqToHom e := by
  subst e
  exact GridHom.hom_ext_cell fun S _ _ g _ _ h X => eq_of_heq (w S g h X)

/-- The bicategory of grids is strict. -/
instance : Bicategory.Strict (GridData k m P Q) where
  id_comp := GridHom.id_comp
  comp_id := GridHom.comp_id
  assoc := GridHom.comp_assoc
  leftUnitor_eqToIso F :=
    Iso.ext (eq_eqToHom (GridHom.id_comp F) fun _ _ _ _ _ _ _ _ => HEq.rfl)
  rightUnitor_eqToIso F :=
    Iso.ext (eq_eqToHom (GridHom.comp_id F) fun _ _ _ _ _ _ _ _ => HEq.rfl)
  associator_eqToIso F G H :=
    Iso.ext (eq_eqToHom (GridHom.comp_assoc F G H) fun _ _ _ _ _ _ _ _ => HEq.rfl)

end GridData

end BraidedDualizability.BrTensModel
