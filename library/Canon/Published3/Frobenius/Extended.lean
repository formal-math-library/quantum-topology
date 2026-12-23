import Canon.CategoryTheory.Monoidal.Frobenius
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Extended Frobenius algebras

A two-dimensional topological field theory for unoriented surfaces gives the circle a commutative
Frobenius algebra `A` with two more data: the involution `φ` of `A` that comes from the
reflection of the circle, and the element `θ` of `A` that comes from the Möbius band, whose
boundary is one circle.  This file gives the laws which these data satisfy.

## Main definition

* `Published3.IsExtendedFrobenius φ θ`: the laws of an extended Frobenius algebra, for a commutative
  Frobenius object `A` of a braided monoidal category, `φ : A ⟶ A` and `θ : 𝟙_ C ⟶ A`.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj

universe v u

namespace Published3

/-- The commutative Frobenius object `A` is an **extended Frobenius algebra** with the involution
`φ` and the crosscap element `θ`: `φ` is a morphism of Frobenius objects with `φ² = 1`, and

* `φ (θ a) = θ a` for all `a`;
* `θ² = μ (φ ⊗ 1) Δ (1)`, where `μ` is the multiplication and `Δ` the comultiplication of `A`.

See more: standard textbooks
Convention: `A` is a commutative Frobenius object of any braided monoidal category. The algebras that field theories give are those over a commutative ring. -/
structure IsExtendedFrobenius {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {A : C} [FrobeniusObj A] [IsCommMonObj A] (φ : A ⟶ A) (θ : 𝟙_ C ⟶ A) :
    Prop where
  /-- `φ` respects the multiplication, the unit, the comultiplication and the counit. -/
  isFrobeniusHom : IsFrobeniusHom φ
  /-- `φ` is an involution. -/
  involutive : φ ≫ φ = 𝟙 A
  /-- `φ` fixes every multiple of `θ`. -/
  crosscap_mul : (θ ▷ A ≫ μ[A]) ≫ φ = θ ▷ A ≫ μ[A]
  /-- The square of `θ` is the product of the two legs of `Δ (1)`, the first one moved by `φ`. -/
  crosscap_sq : (λ_ (𝟙_ C)).inv ≫ (θ ⊗ₘ θ) ≫ μ[A] = η[A] ≫ Δ[A] ≫ φ ▷ A ≫ μ[A]

end Published3
