/-
Separable algebra objects in a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Separable algebra objects

An algebra object `A` of a monoidal category (a monoid object, Mathlib's `MonObj A`) is
separable when its multiplication `A ⊗ A ⟶ A` has a section that is a morphism of
`A`-`A`-bimodules, where `A` acts on `A ⊗ A` by multiplication on the outer factors.

* `TensorCat.IsSeparableAlgebra A`: the algebra object `A` is separable.

For the category of modules over a commutative ring `k` this is the classical notion of a
separable `k`-algebra: the image of the unit under such a section is a separability idempotent.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonObj

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- An algebra object `A` of a monoidal category is separable when there is a morphism
`s : A ⟶ A ⊗ A` with `s ≫ μ = 𝟙 A` that commutes with the left and the right action of `A`:
multiplying on the left and then applying `s` is the same as applying `s` to the second
factor of `A ⊗ A` and then multiplying the first two factors of `A ⊗ A ⊗ A`, and likewise on
the right. In other words the multiplication `μ : A ⊗ A ⟶ A` has a section in the category
of `A`-`A`-bimodules.

Convention: stated for an algebra object of any monoidal category; no semisimplicity, finiteness or linearity of the ambient category is required.

See more: dsps-dualizable-tensor-categories p.53 -/
def IsSeparableAlgebra (A : C) [MonObj A] : Prop :=
  ∃ s : A ⟶ A ⊗ A,
    s ≫ μ[A] = 𝟙 A ∧
      A ◁ s ≫ (α_ A A A).inv ≫ μ[A] ▷ A = μ[A] ≫ s ∧
        s ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] = μ[A] ≫ s

end TensorCat
