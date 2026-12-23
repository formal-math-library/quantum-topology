/-
Tests for the adjunction between the actions of dual objects.
-/
import Canon.Published.TensorCategory.ActionAdjunction
import Mathlib

/-!
# Tests for the adjunction between the actions of dual objects

* For a monoidal category acting on itself the adjunction is Mathlib's `tensorLeftAdjunction`.
* For finite-dimensional vector spaces the counit `V* ⊗ (V ⊗ W) ⟶ W` evaluates the linear form on
  the first factor.
* The bijection `Hom(X* ⊙ m, n) ≃ Hom(m, X ⊙ n)` is natural in `X`.
-/

namespace Published.TensorCategory

namespace ActionAdjunctionSanity

open CategoryTheory MonoidalCategory MonoidalLeftAction

section General

variable {C : Type*} [Category* C] [MonoidalCategory C] {M : Type*} [Category* M]
  [MonoidalLeftAction C M]

/-- Value. The counit is the action of the evaluation. -/
theorem actionAdjunction_counit_app (X Y : C) [ExactPairing X Y] (m : M) :
    (actionAdjunction X Y).counit.app m = (αₗ Y X m).inv ≫ ε_ X Y ⊵ₗ m ≫ (λₗ m).hom :=
  rfl

/-- Property. For the action of `C` on itself the bijection is that of Mathlib. -/
theorem actionAdjunction_homEquiv_self (X Y A B : C) [ExactPairing X Y] (f : Y ⊗ A ⟶ B) :
    (actionAdjunction X Y).homEquiv A B f = tensorLeftHomEquiv A X Y B f := by
  change ((λ_ A).inv ≫ η_ X Y ▷ A ≫ (α_ X Y A).hom) ≫ X ◁ f =
    (λ_ A).inv ≫ η_ X Y ▷ A ≫ (α_ X Y A).hom ≫ X ◁ f
  simp only [Category.assoc]

/-- Property. The bijection is natural in the acting object. -/
theorem actionAdjunction_homEquiv_naturality {X X' : C} [HasRightDual X] [HasRightDual X']
    (f : X ⟶ X') {m n : M} (g : Xᘁ ⊙ₗ m ⟶ n) :
    (actionAdjunction X' X'ᘁ).homEquiv m n (fᘁ ⊵ₗ m ≫ g) =
      (actionAdjunction X Xᘁ).homEquiv m n g ≫ f ⊵ₗ n := by
  change ((λₗ m).inv ≫ η_ X' X'ᘁ ⊵ₗ m ≫ (αₗ X' X'ᘁ m).hom) ≫ X' ⊴ₗ (fᘁ ⊵ₗ m ≫ g) =
    (((λₗ m).inv ≫ η_ X Xᘁ ⊵ₗ m ≫ (αₗ X Xᘁ m).hom) ≫ X ⊴ₗ g) ≫ f ⊵ₗ n
  have h := congrArg (· ⊵ₗ m) (coevaluation_comp_rightAdjointMate f)
  simp only [comp_actionHomLeft, whiskerLeft_actionHomLeft, whiskerRight_actionHomLeft] at h
  simp only [← Category.assoc, Iso.cancel_iso_inv_right] at h
  simp only [Category.assoc, actionHomRight_comp] at h ⊢
  rw [reassoc_of% h, action_exchange]

end General

section VectorSpaces

universe u

open FGModuleCat

variable (K : Type u) [Field K] (V W : FGModuleCat.{u} K)

/-- Example. For vector spaces the counit `V* ⊗ (V ⊗ W) ⟶ W` sends `f ⊗ v ⊗ w` to `f(v) w`. -/
theorem counit_vectorSpace (f : Module.Dual K V) (v : V) (w : W) :
    ((actionAdjunction V (FGModuleCatDual K V)).counit.app W).hom.hom (f ⊗ₜ[K] (v ⊗ₜ[K] w)) =
      f v • w := by
  change TensorProduct.lid K W (contractLeft K V (f ⊗ₜ[K] v) ⊗ₜ[K] w) = f v • w
  rw [TensorProduct.lid_tmul, contractLeft_apply]

end VectorSpaces

end ActionAdjunctionSanity

end Published.TensorCategory
