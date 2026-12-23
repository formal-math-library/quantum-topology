import Canon.Other.Proofs.Lemmas.StateSum.Bending
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Cups and crossings against functionals

A cup under a functional bends the morphism of the functional back, and a strand that passes
the bundle of a functional is free of it.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.CraneYetter

open StateSum

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A cup and a cap on the same object in front of a morphism into it undo each other. -/
theorem cup_comp_functional {Z a : C} (h : Z ⟶ a) :
    (λ_ Z).inv ≫ η_ a (aᘁ : C) ▷ Z ≫ (α_ _ _ _).hom ≫
      a ◁ ((aᘁ : C) ◁ h ≫ ε_ a (aᘁ : C)) ≫ (ρ_ a).hom = h := by
  calc
    _ = 𝟙 Z ⊗≫ (η_ a (aᘁ : C) ▷ Z ≫ (a ⊗ (aᘁ : C)) ◁ h) ⊗≫ a ◁ ε_ a (aᘁ : C) ⊗≫ 𝟙 a := by monoidal
    _ = 𝟙 Z ⊗≫ h ⊗≫ (η_ a (aᘁ : C) ▷ a ⊗≫ a ◁ ε_ a (aᘁ : C)) ⊗≫ 𝟙 a := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

/-- A cup undoes bending down the left leg. -/
theorem cup_comp_bendL {X Y a : C} (δ : X ⟶ a ⊗ Y) :
    (λ_ X).inv ≫ η_ a (aᘁ : C) ▷ X ≫ (α_ _ _ _).hom ≫ a ◁ bendL (Iso.refl (aᘁ : C)) δ = δ := by
  simp only [bendL, capL, Iso.refl_hom, id_whiskerRight, Category.id_comp]
  calc
    _ = 𝟙 X ⊗≫ (η_ a (aᘁ : C) ▷ X ≫ (a ⊗ (aᘁ : C)) ◁ δ) ⊗≫ a ◁ ε_ a (aᘁ : C) ▷ Y ⊗≫
      𝟙 _ := by monoidal
    _ = 𝟙 X ⊗≫ δ ⊗≫ (η_ a (aᘁ : C) ▷ a ⊗≫ a ◁ ε_ a (aᘁ : C)) ▷ Y ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [evaluation_coevaluation'']; monoidal

variable [BraidedCategory C]

omit [RightRigidCategory C] in
/-- A strand that an inverse crossing takes past a functional is free of it. -/
theorem braiding_inv_comp_functional {S Z : C} (φ : S ⟶ 𝟙_ C) :
    (β_ Z S).inv ≫ Z ◁ φ ≫ (ρ_ Z).hom = φ ▷ Z ≫ (λ_ Z).hom := by
  rw [← Category.assoc, ← BraidedCategory.braiding_inv_naturality_left, Category.assoc,
    braiding_inv_tensorUnit_right]
  simp

omit [RightRigidCategory C] in
/-- A strand that a crossing takes past a functional is free of it. -/
theorem braiding_comp_functional {S Z : C} (φ : S ⟶ 𝟙_ C) :
    (β_ Z S).hom ≫ φ ▷ Z ≫ (λ_ Z).hom = Z ◁ φ ≫ (ρ_ Z).hom := by
  rw [← Category.assoc, ← BraidedCategory.braiding_naturality_right, Category.assoc,
    braiding_tensorUnit_right]
  simp

end Canon.CraneYetter
