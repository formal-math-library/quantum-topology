/-
The tensor product of two 1-morphisms in a semistrict monoidal 2-category.
-/
import Canon.CategoryTheory.Bicategory.Semistrict.Basic
import Mathlib.CategoryTheory.Products.Basic

/-!
# The nudged tensor product in a semistrict monoidal 2-category

A semistrict monoidal 2-category has a tensor product of an object with a 1-morphism, on either
side, but none of two 1-morphisms `f : A ⟶ A'` and `g : X ⟶ X'`: both `(f ⊗ X') ∘ (A ⊗ g)` and
`(A' ⊗ g) ∘ (f ⊗ X)` deserve the name, and the interchange 2-isomorphism relates them. One of them
is chosen here.

## Main definitions

* `Published2.GrayMonoid.nudgedTensor`: the tensor product `(f, g) ↦ (f ⊗ X') ∘ (A ⊗ g)` of two
  1-morphisms, and of two 2-morphisms, as a functor.
-/

namespace Published2.GrayMonoid

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]

/-- The *nudged* tensor product in a semistrict monoidal 2-category. For 1-morphisms `f : A ⟶ A'`
and `g : X ⟶ X'` it is `f ⊗ g = (f ⊗ X') ∘ (A ⊗ g)`, so `g` comes first; for 2-morphisms
`α : f ⟶ f'` and `β : g ⟶ g'` it is the horizontal composite `(α ⊗ X') ∘ (A ⊗ β)`. It is functorial
for the composition of 2-morphisms.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.37
Convention: `≫` composes in diagrammatic order, so `(f ⊗ X') ∘ (A ⊗ g)` is `(tensorLeft A).obj g ≫ (tensorRight X').obj f`. -/
def nudgedTensor (M : SemistrictMonoidal B) (A A' X X' : B) :
    (A ⟶ A') × (X ⟶ X') ⥤ (M.tensorObj A X ⟶ M.tensorObj A' X') where
  obj p := (M.tensorLeft A).obj p.2 ≫ (M.tensorRight X').obj p.1
  map {p q} η := ((M.tensorLeft A).map η.2 ▷ (M.tensorRight X').obj p.1) ≫
    ((M.tensorLeft A).obj q.2 ◁ (M.tensorRight X').map η.1)
  map_comp η θ := by simp [whisker_exchange_assoc]

end Published2.GrayMonoid
