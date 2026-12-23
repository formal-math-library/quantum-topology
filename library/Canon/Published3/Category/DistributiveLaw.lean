/-
Distributive laws between algebras of a monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Distributive laws between algebras of a monoidal category

A distributive law, or twisting map, of an algebra `B` over an algebra `A` moves the elements of `B`
past those of `A`, and makes `A ⊗ B` an algebra.  For several algebras in a row one such law for
each pair is needed, and the laws of three algebras have to satisfy the braid relation.

## Main definitions

* `Published3.twistedMul Ω`: the product on `A ⊗ B` that a morphism `Ω : B ⊗ A ⟶ A ⊗ B` gives.
* `Published3.IsDistributiveLaw A B Ω`: the morphism `Ω` is a distributive law of `B` over `A`.
* `Published3.IsDistributiveFamily A Ω`: compatible distributive laws between the algebras of a
  family.
-/

namespace Published3

open CategoryTheory MonoidalCategory MonObj

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product `(A ⊗ B) ⊗ (A ⊗ B) ⟶ A ⊗ B` that a morphism `Ω : B ⊗ A ⟶ A ⊗ B` gives: `Ω` in the
two middle factors, and then the products of `A` and of `B`.

See more: bruguieres-virelizier-quantum-double-hopf p.20 -/
def twistedMul {A B : C} [MonObj A] [MonObj B] (Ω : B ⊗ A ⟶ A ⊗ B) : (A ⊗ B) ⊗ (A ⊗ B) ⟶ A ⊗ B :=
  (α_ A B (A ⊗ B)).hom ≫ A ◁ ((α_ B A B).inv ≫ Ω ▷ B ≫ (α_ A B B).hom) ≫ (α_ A A (B ⊗ B)).inv ≫
    (μ[A] ⊗ₘ μ[B])

/-- The morphism `Ω : B ⊗ A ⟶ A ⊗ B` is a **distributive law** of the algebra `B` over the algebra
`A`, also called a twisting map: moving an element of `B` past a product of `A` moves it past one
factor after the other, a product of `B` moves past an element of `A` one factor after the other,
and the two units move freely.

See more: bruguieres-virelizier-quantum-double-hopf p.20 -/
structure IsDistributiveLaw (A B : C) [MonObj A] [MonObj B] (Ω : B ⊗ A ⟶ A ⊗ B) : Prop where
  /-- The unit of `A` moves freely. -/
  one_left : B ◁ η[A] ≫ Ω = (ρ_ B).hom ≫ (λ_ B).inv ≫ η[A] ▷ B
  /-- The unit of `B` moves freely. -/
  one_right : η[B] ▷ A ≫ Ω = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ η[B]
  /-- A product of `A` is passed one factor after the other. -/
  mul_left :
    B ◁ μ[A] ≫ Ω =
      (α_ B A A).inv ≫ Ω ▷ A ≫ (α_ A B A).hom ≫ A ◁ Ω ≫ (α_ A A B).inv ≫ μ[A] ▷ B
  /-- A product of `B` moves one factor after the other. -/
  mul_right :
    μ[B] ▷ A ≫ Ω =
      (α_ B B A).hom ≫ B ◁ Ω ≫ (α_ B A B).inv ≫ Ω ▷ B ≫ (α_ A B B).hom ≫ A ◁ μ[B]

/-- The morphisms `Ω i j : A j ⊗ A i ⟶ A i ⊗ A j`, for `i < j`, are **compatible twisting maps**
between the algebras `A i`: each is a distributive law of `A j` over `A i`, and for `i < j < k` the
two ways to turn `A k ⊗ A j ⊗ A i` into `A i ⊗ A j ⊗ A k` agree.  This is the condition under which
the iterated twisted tensor product of the algebras is defined and does not depend on brackets.

See more: standard notion (P. Jara Martínez, J. López Peña, F. Panaite, F. Van Oystaeyen, On iterated twisted
tensor products of algebras, 2008) -/
structure IsDistributiveFamily {ι : Type w} [Preorder ι] (A : ι → C) [∀ i, MonObj (A i)]
    (Ω : ∀ i j : ι, i < j → (A j ⊗ A i ⟶ A i ⊗ A j)) : Prop where
  /-- Each of the morphisms is a distributive law. -/
  isDistributiveLaw (i j : ι) (h : i < j) : IsDistributiveLaw (A i) (A j) (Ω i j h)
  /-- The braid relation. -/
  braid (i j k : ι) (hij : i < j) (hjk : j < k) :
    (α_ (A k) (A j) (A i)).hom ≫ A k ◁ Ω i j hij ≫ (α_ (A k) (A i) (A j)).inv ≫
        Ω i k (hij.trans hjk) ▷ A j ≫ (α_ (A i) (A k) (A j)).hom ≫ A i ◁ Ω j k hjk =
      Ω j k hjk ▷ A i ≫ (α_ (A j) (A k) (A i)).hom ≫ A j ◁ Ω i k (hij.trans hjk) ≫
        (α_ (A j) (A i) (A k)).inv ≫ Ω i j hij ▷ A k ≫ (α_ (A i) (A j) (A k)).hom

end Published3
