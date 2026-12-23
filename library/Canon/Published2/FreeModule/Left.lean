import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# The free left module functor

For an algebra `A` of a monoidal category `C`, the free left module functor takes an object `X` to
the left module `A ⊗ X`.

## Main definition

* `Published2.FreeModule.freeLeft A`: this functor.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Published2.FreeModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (A : C) [MonObj A]

/-- The free module functor of an algebra `A` of a monoidal category `C`, from `C` to the category
of left `A`-modules: an object `X` goes to `A ⊗ X`, on which `A` acts by multiplication from the
left, and a morphism `f` goes to `A ⊗ f`.

Convention: `A` is any algebra of any monoidal category; the source takes a commutative algebra of a braided category, or the algebra of functions on a finite group. For right modules see `Published2.FreeModule.free`.

See more: kirillov-ostrik-ade p.7
See more: dgno-braided-fusion-i p.42 -/
def freeLeft : C ⥤ Mod C A where
  obj X :=
    { X := A ⊗ X
      mod :=
        { smul := (α_ A A X).inv ≫ μ[A] ▷ X
          one_smul := by
            change η[A] ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X = (λ_ (A ⊗ X)).hom
            rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.one_mul]
            monoidal
          mul_smul := by
            change μ[A] ▷ (A ⊗ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
              (α_ A A (A ⊗ X)).hom ≫ A ◁ ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ (α_ A A X).inv ≫ μ[A] ▷ X
            rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight, MonObj.mul_assoc]
            monoidal } }
  map {X Y} f := Mod.Hom.mk' (A ◁ f) (by
    change ((α_ A A X).inv ≫ μ[A] ▷ X) ≫ A ◁ f = A ◁ A ◁ f ≫ (α_ A A Y).inv ≫ μ[A] ▷ Y
    rw [Category.assoc, ← whisker_exchange, associator_inv_naturality_right_assoc])
  map_id X := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_id A X)
  map_comp f g := Mod.hom_ext _ _ (MonoidalCategory.whiskerLeft_comp A f g)

end Published2.FreeModule
