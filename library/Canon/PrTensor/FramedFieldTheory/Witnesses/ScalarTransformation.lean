/-
Multiplication by a scalar as a transformation of the identity functor of vector spaces.
-/
import Canon.PrTensor.FramedFieldTheory
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Scalar transformations

Multiplication by a scalar is a bimodule transformation of the identity endofunctor of the
category of vector spaces.

* `PrTensor.FramedFieldTheorySanity.exists_app_eq_smul`: this statement.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor TensorCat

namespace PrTensor.FramedFieldTheorySanity

variable {k : Type u} [Field k]

/-- Tensoring on the left with an object commutes with multiplication by a scalar. -/
theorem whiskerLeft_smul_id (c : k) (a m : ModuleCat.{u} k) :
    𝟙 _ ≫ (a ◁ (c • 𝟙 m)) = (c • 𝟙 (a ⊗ m)) ≫ 𝟙 _ := by simp

/-- Tensoring on the right with an object commutes with multiplication by a scalar. -/
theorem smul_id_whiskerRight (c : k) (m d : ModuleCat.{u} k) :
    𝟙 _ ≫ ((c • 𝟙 m) ▷ d) = (c • 𝟙 (m ⊗ d)) ≫ 𝟙 _ := by simp

/-- Multiplication by a scalar is natural. -/
theorem comp_smul_id (c : k) {m m' : ModuleCat.{u} k} (f : m ⟶ m') :
    f ≫ (c • 𝟙 m') = (c • 𝟙 m) ≫ f := by simp

/-- Multiplication by a scalar is a transformation of the identity endofunctor of the category
of vector spaces. -/
theorem exists_app_eq_smul (c : k) :
    ∃ η : (𝟙 (TensPresentation.unitBimod k)) ⟶ 𝟙 (TensPresentation.unitBimod k),
      ∀ m : ModuleCat.{u} k, η.1.app m = c • 𝟙 m :=
  ⟨⟨{ app := fun (m : ModuleCat.{u} k) => c • 𝟙 m, naturality := fun _ _ f => comp_smul_id c f },
    fun a m => whiskerLeft_smul_id c a m, fun m d => smul_id_whiskerRight c m d⟩, fun _ => rfl⟩

end PrTensor.FramedFieldTheorySanity
