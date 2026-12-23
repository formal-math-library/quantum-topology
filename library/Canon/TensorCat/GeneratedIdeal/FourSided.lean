/-
Four-sided ideals of preadditive monoidal categories.
-/
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Four-sided ideals

In a preadditive monoidal category the morphisms between two objects form an abelian group, and
composition and the tensor product are biadditive.  A four-sided ideal is what such a category can
be divided by: a family of subgroups that is stable under composition and under the tensor product,
each from both sides.

* `FurtherNotions.FourSidedIdeal C`: the four-sided ideals of `C`.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace FurtherNotions

/-- A four-sided ideal of a preadditive monoidal category `C`: a subgroup `hom X Y` of every group
of morphisms `X ⟶ Y`, such that composing a member with any morphism of `C`, before or after, gives
a member, and tensoring a member with any morphism of `C`, on the right or on the left, gives a
member.

Convention: the monoidal category need not be strict.

See more: habiro-bottom-tangles p.68 -/
structure FourSidedIdeal (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] where
  /-- The subgroup of the morphisms from `X` to `Y` that belong to the ideal. -/
  hom (X Y : C) : AddSubgroup (X ⟶ Y)
  /-- Condition (1): a member followed by any morphism is a member. -/
  comp_mem_right {X Y Z : C} {f : X ⟶ Y} (hf : f ∈ hom X Y) (g : Y ⟶ Z) : f ≫ g ∈ hom X Z
  /-- Condition (1): any morphism followed by a member is a member. -/
  comp_mem_left {X Y Z : C} {f : X ⟶ Y} (hf : f ∈ hom X Y) (g : Z ⟶ X) : g ≫ f ∈ hom Z Y
  /-- Condition (2): a member tensored with any morphism on the right is a member. -/
  tensor_mem_right {X Y X' Y' : C} {f : X ⟶ Y} (hf : f ∈ hom X Y) (g : X' ⟶ Y') :
    f ⊗ₘ g ∈ hom (X ⊗ X') (Y ⊗ Y')
  /-- Condition (2): a member tensored with any morphism on the left is a member. -/
  tensor_mem_left {X Y X' Y' : C} {f : X ⟶ Y} (hf : f ∈ hom X Y) (g : X' ⟶ Y') :
    g ⊗ₘ f ∈ hom (X' ⊗ X) (Y' ⊗ Y)

end FurtherNotions
