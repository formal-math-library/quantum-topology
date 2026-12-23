/-
The actions of dual objects on a module category are adjoint functors.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Duals act on a module category by adjoint functors

Let a monoidal category `C` act on a category `M`, and let `Y` be a dual of the object `X` of `C`,
with evaluation `Y ⊗ X ⟶ 𝟙` and coevaluation `𝟙 ⟶ X ⊗ Y`. Then `Y ⊙ₗ - : M ⥤ M` is left adjoint to
`X ⊙ₗ -`: the counit `Y ⊙ₗ X ⊙ₗ m ⟶ m` and the unit `m ⟶ X ⊙ₗ Y ⊙ₗ m` are given by the action of the
evaluation and of the coevaluation on `m`. This is
`Published.TensorCategory.actionAdjunction X Y`.
-/

namespace Published.TensorCategory

open CategoryTheory MonoidalCategory MonoidalLeftAction

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : Type*} [Category* M]
  [MonoidalLeftAction C M]

/-- The triangle identity at `Y ⊙ₗ m`, from the one of the duality of `X` and `Y`. -/
theorem actionLeft_coevaluation_evaluation (X Y : C) [ExactPairing X Y] (m : M) :
    Y ⊴ₗ ((λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom) ≫
      (αₗ Y X (Y ⊙ₗ m)).inv ≫ ε_ X Y ⊵ₗ (Y ⊙ₗ m) ≫ (λₗ (Y ⊙ₗ m)).hom = 𝟙 _ := by
  have h₁ : (α_ Y X Y).inv ⊵ₗ m = (αₗ Y (X ⊗ Y) m).hom ≫ Y ⊴ₗ (αₗ X Y m).hom ≫
      (αₗ Y X (Y ⊙ₗ m)).inv ≫ (αₗ (Y ⊗ X) Y m).inv := by
    rw [← cancel_epi ((α_ Y X Y).hom ⊵ₗ m), hom_inv_actionHomLeft]
    simp
  have h₂ : (λₗ (Y ⊙ₗ m)).hom = (αₗ (𝟙_ C) Y m).inv ≫ (λ_ Y).hom ⊵ₗ m := by simp
  have h := congrArg (· ⊵ₗ m) (ExactPairing.coevaluation_evaluation X Y)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft, h₁,
    Category.assoc, Iso.inv_hom_id_assoc, rightUnitor_actionHom, Iso.cancel_iso_hom_left] at h
  rw [h₂]
  simp only [actionHomRight_comp, Category.assoc]
  rw [reassoc_of% h, inv_hom_actionHomLeft, Category.comp_id, actionHomRight_inv_hom]

/-- The triangle identity at `X ⊙ₗ m`, from the one of the duality of `X` and `Y`. -/
theorem actionLeft_evaluation_coevaluation (X Y : C) [ExactPairing X Y] (m : M) :
    ((λₗ (X ⊙ₗ m)).inv ≫ η_ X Y ⊵ₗ (X ⊙ₗ m) ≫ (αₗ X Y (X ⊙ₗ m)).hom) ≫
      X ⊴ₗ ((αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom) = 𝟙 _ := by
  have h₁ : (α_ X Y X).hom ⊵ₗ m = (αₗ (X ⊗ Y) X m).hom ≫ (αₗ X Y (X ⊙ₗ m)).hom ≫
      X ⊴ₗ (αₗ Y X m).inv ≫ (αₗ X (Y ⊗ X) m).inv := by
    rw [← cancel_mono ((αₗ X (Y ⊗ X) m).hom ≫ X ⊴ₗ (αₗ Y X m).hom), associator_actionHom]
    simp
  have h₂ : (ρ_ X).inv ⊵ₗ m = X ⊴ₗ (λₗ m).inv ≫ (αₗ X (𝟙_ C) m).inv := by
    rw [← cancel_epi ((ρ_ X).hom ⊵ₗ m), hom_inv_actionHomLeft, rightUnitor_actionHom]
    simp
  have h := congrArg (· ⊵ₗ m) (ExactPairing.evaluation_coevaluation X Y)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft, h₁, h₂,
    Category.assoc, Iso.inv_hom_id_assoc, leftUnitor_actionHom, Iso.cancel_iso_hom_left] at h
  simp only [← Category.assoc, Iso.cancel_iso_inv_right] at h
  simp only [actionHomRight_comp, ← Category.assoc] at h ⊢
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% h]
  simp

/-- Let `Y` be a dual of `X`, with evaluation `ε : Y ⊗ X ⟶ 𝟙` and coevaluation `η : 𝟙 ⟶ X ⊗ Y`. On
a module category the functor `Y ⊙ₗ -` is *left adjoint* to the functor `X ⊙ₗ -`, by the counit
`Y ⊙ₗ X ⊙ₗ m ≅ (Y ⊗ X) ⊙ₗ m ⟶ 𝟙 ⊙ₗ m ≅ m` given by `ε` and the unit
`m ≅ 𝟙 ⊙ₗ m ⟶ (X ⊗ Y) ⊙ₗ m ≅ X ⊙ₗ Y ⊙ₗ m` given by `η`.

See more: egno-tensor-categories p.150
Convention: the source's left dual `X*` is the second object of Mathlib's `ExactPairing X Y`; the isomorphism (7.5) of the source is the bijection `homEquiv` of this adjunction. -/
def actionAdjunction (X Y : C) [ExactPairing X Y] : actionLeft M Y ⊣ actionLeft M X where
  unit :=
    { app m := (λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom
      naturality m n f := by
        change f ≫ (λₗ n).inv ≫ η_ X Y ⊵ₗ n ≫ (αₗ X Y n).hom =
          ((λₗ m).inv ≫ η_ X Y ⊵ₗ m ≫ (αₗ X Y m).hom) ≫ X ⊴ₗ Y ⊴ₗ f
        have h : (αₗ X Y m).hom ≫ X ⊴ₗ Y ⊴ₗ f = (X ⊗ Y) ⊴ₗ f ≫ (αₗ X Y n).hom := by simp
        simp only [Category.assoc, h]
        rw [← actionUnitIso_inv_naturality_assoc, ← action_exchange_assoc] }
  counit :=
    { app m := (αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom
      naturality m n f := by
        change Y ⊴ₗ X ⊴ₗ f ≫ (αₗ Y X n).inv ≫ ε_ X Y ⊵ₗ n ≫ (λₗ n).hom =
          ((αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom) ≫ f
        have h : Y ⊴ₗ X ⊴ₗ f ≫ (αₗ Y X n).inv = (αₗ Y X m).inv ≫ (Y ⊗ X) ⊴ₗ f := by simp
        rw [reassoc_of% h, action_exchange_assoc]
        simp only [Category.assoc, actionUnitIso_hom_naturality] }
  left_triangle_components := actionLeft_coevaluation_evaluation X Y
  right_triangle_components := actionLeft_evaluation_coevaluation X Y

end Published.TensorCategory
