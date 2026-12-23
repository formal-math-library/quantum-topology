import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.CategoryTheory.Monoidal.Linear

/-!
# Tensor ideals

A tensor ideal `I` of a linear monoidal category `C` over a field `k` assigns to every pair of
objects a subspace `I.hom X Y` of the morphisms `X ⟶ Y`, stable under composition and under
tensor product with arbitrary morphisms of `C`, on either side.

The quotient of `C` by a tensor ideal, a linear monoidal category again, is in
`Canon.TensorCat.QuotientMonoidal`, and its duals and pivotal structure are in
`Canon.TensorCat.QuotientPivotal`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory

/-- A tensor ideal of a linear monoidal category `C` over a field `k`: a subspace `hom X Y` of
every morphism space `X ⟶ Y`, such that composing a member with any morphism of `C`, before or
after, gives a member, and tensoring a member with any morphism of `C`, on the right or on the
left, gives a member.

See more: etingof-ostrik-semisimplification p.3 -/
structure TensorIdeal (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] where
  /-- The subspace of the morphisms from `X` to `Y` that belong to the ideal. -/
  hom (X Y : C) : Submodule k (X ⟶ Y)
  /-- Condition (1): composites of a member with arbitrary morphisms are members. -/
  comp_mem {X Y Z : C} {α : X ⟶ Y} (hα : α ∈ hom X Y) (β : Y ⟶ Z) (γ : Z ⟶ X) :
    γ ≫ α ∈ hom Z Y ∧ α ≫ β ∈ hom X Z
  /-- Condition (2): tensor products of a member with arbitrary morphisms are members. -/
  tensor_mem {X Y Z T : C} {α : X ⟶ Y} (hα : α ∈ hom X Y) (β : Z ⟶ T) :
    α ⊗ₘ β ∈ hom (X ⊗ Z) (Y ⊗ T) ∧ β ⊗ₘ α ∈ hom (Z ⊗ X) (T ⊗ Y)

end CategoryTheory
