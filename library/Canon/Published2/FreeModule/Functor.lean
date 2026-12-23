import Canon.TensorCat.RightModule

/-!
# The free module functor

For an algebra `A` of a monoidal category `C`, the free module functor takes an object `X` to the
right module `X ⊗ A`.
-/

universe v u

open CategoryTheory MonoidalCategory MonObj

namespace Published2.FreeModule

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The free module functor of an algebra `A` of a monoidal category `C`, from `C` to the category
of right `A`-modules: an object `X` goes to `X ⊗ A`, on which `A` acts by multiplication from the
right, and a morphism `f` goes to `f ⊗ A`.

Convention: `A` is any algebra of any monoidal category; the source takes a connected étale algebra of a braided fusion category.

See more: dmno-witt-group-non p.12 -/
def free (A : C) [MonObj A] : C ⥤ TensorCat.RightMod A where
  obj := TensorCat.RightMod.free A
  map {X Y} f := ⟨f ▷ A, by
    change ((α_ X A A).hom ≫ X ◁ μ[A]) ≫ f ▷ A = (f ▷ A) ▷ A ≫ (α_ Y A A).hom ≫ Y ◁ μ[A]
    rw [Category.assoc, whisker_exchange, associator_naturality_left_assoc]⟩
  map_id X := Subtype.ext (id_whiskerRight X A)
  map_comp f g := Subtype.ext (comp_whiskerRight f g A)

end Published2.FreeModule
