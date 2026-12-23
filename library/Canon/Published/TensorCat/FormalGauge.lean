/-
Formal gauge transformations of a tensor category.
-/
import Canon.TensorCat.FormalExt

/-!
# Formal gauge transformations of a tensor category

A formal deformation of a preadditive monoidal category `C` replaces the constraints of `C` by
power series. Two deformations are equivalent when the identity functor carries a monoidal
structure from one to the other whose structure maps are identities modulo `x`. These structure
maps alone are a *formal gauge transformation* of `C`; they do not refer to a deformation.

## Main definitions

* `Published.TensorCat.FormalGauge`: a formal gauge transformation.
-/

namespace Published.TensorCat

open CategoryTheory MonoidalCategory
open _root_.TensorCat _root_.TensorCat.FormalExt

universe v u

/-- A formal gauge transformation of a preadditive monoidal category `C`: structure maps for a
monoidal functor between formal deformations of `C` whose underlying functor is the identity.
They are power series of morphisms of `C`, namely an automorphism `tensor X Y` of `X ⊗ Y` for all
objects `X` and `Y`, natural in both, and an automorphism `unit` of the unit object; modulo `x`
all of them are identities.

See more: crane-yetter-deformations-tensor-categories p.2
Convention: naturality is asked against constant series only (this gives it for all series). -/
@[ext]
structure FormalGauge (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C] where
  /-- The structure map at a tensor product. -/
  tensor (X Y : C) : of (X ⊗ Y) ≅ of (X ⊗ Y)
  tensor_zero : ∀ X Y : C, (tensor X Y).hom 0 = 𝟙 (X ⊗ Y)
  tensor_naturality : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    const (f ⊗ₘ g) ≫ (tensor Y₁ Y₂).hom = (tensor X₁ X₂).hom ≫ const (f ⊗ₘ g)
  /-- The structure map at the unit object. -/
  unit : of (𝟙_ C) ≅ of (𝟙_ C)
  unit_zero : unit.hom 0 = 𝟙 (𝟙_ C)

end Published.TensorCat
