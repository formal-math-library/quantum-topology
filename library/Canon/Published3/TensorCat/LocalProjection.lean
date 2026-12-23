/-
The local projector of a free module.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The local projector of a free module

Let `A` be a commutative separable algebra of a braided monoidal category.  The free module `X ⊗ A`
on an object `X` has a largest local quotient.  This file defines the idempotent of `X ⊗ A` with
that quotient as its image.

## Main definition

* `Published3.localProjection s X`: the local projector of the free module `X ⊗ A`, for a section
  `s` of the multiplication of `A`.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory MonObj

/-- The **local projector** of the free module `X ⊗ A` over an algebra `A` of a braided monoidal
category. A strand `A` is split off from the factor `A` by the morphism `s : A ⟶ A ⊗ A`, led once
around `X` and multiplied with the factor `A` again. If `A` is commutative and `s` is a morphism of
bimodules with `s ≫ μ = 𝟙 A`, this is an idempotent morphism of modules.

See more: standard notion (Fröhlich, Fuchs, Runkel, Schweigert, Correspondences of ribbon categories, Section 3)
Convention: the source has the free left module `A ⊗ X` over a Frobenius algebra whose coproduct `s` is a section of the multiplication; here the algebra acts from the right. -/
def localProjection {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {A : C}
    [MonObj A] (s : A ⟶ A ⊗ A) (X : C) : X ⊗ A ⟶ X ⊗ A :=
  X ◁ s ≫ (α_ X A A).inv ≫ ((β_ X A).hom ≫ (β_ A X).hom) ▷ A ≫ (α_ X A A).hom ≫ X ◁ μ[A]

end Published3
