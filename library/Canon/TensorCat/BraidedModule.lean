/-
Braided module categories over a braided monoidal category.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braided module categories

Let `A` be a braided monoidal category with braiding `σ`, and let `M` be a right module
category over `A`, with action `m ⊙ᵣ x`. A braided module category structure on `M` is an
automorphism `E_{m,x}` of `m ⊙ᵣ x` for every object `m` of `M` and every object `x` of `A`,
natural in `m` and `x`, that is compatible with the action and with the tensor product of `A`
through the braiding.

* `TensorCat.BraidedModuleCategory A M`: the braided module category structures on the right
  `A`-module category `M`.

The right module category is Mathlib's `MonoidalRightAction A M`, with associativity constraint
`αᵣ m x y : m ⊙ᵣ (x ⊗ y) ≅ (m ⊙ᵣ x) ⊙ᵣ y`. A morphism `g` of `A` acts on `m ⊙ᵣ x` as `m ⊴ᵣ g`
and a morphism `f` of `M` as `f ⊵ᵣ x`. The category `A` acting on itself on the right by the
tensor product, with the inverses of the double braidings, is the first example.
-/

universe v₁ v₂ u₁ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalRightAction

/-- A braided module category structure on a right module category `M` over a braided monoidal
category `A` with braiding `σ`: automorphisms `E_{m,x}` of `m ⊙ᵣ x`, natural in the object `m`
of `M` and the object `x` of `A`, such that

* `E_{m ⊙ᵣ x, y} = σ_{x,y}⁻¹ ∘ E_{m,y} ∘ σ_{y,x}⁻¹` on `(m ⊙ᵣ x) ⊙ᵣ y`, and
* `E_{m, x ⊗ y} = E_{m,x} ∘ E_{m ⊙ᵣ x, y} ∘ σ_{y,x} ∘ σ_{x,y}` on `m ⊙ᵣ (x ⊗ y)`,

where a braiding acts on the factors from `A`, `E_{m,y}` acts on `(m ⊙ᵣ y) ⊙ᵣ x` and `E_{m,x}`
on `(m ⊙ᵣ x) ⊙ᵣ y` through the first factor, and the associativity constraints of the action
are put in where the sources and targets require them.

See more: bzbj-quantum-character-varieties p.16
See more: bzbj-quantum-character-varieties p.17
See more: bzbj-quantum-character-varieties p.16 -/
structure BraidedModuleCategory (A : Type u₁) [Category.{v₁} A] [MonoidalCategory A]
    [BraidedCategory A] (M : Type u₂) [Category.{v₂} M] [MonoidalRightAction A M] where
  /-- The automorphism `E_{m,x}` of `m ⊙ᵣ x`. -/
  aut (m : M) (x : A) : m ⊙ᵣ x ≅ m ⊙ᵣ x
  /-- The automorphisms `E_{m,x}` are natural in `m` and in `x`. -/
  aut_naturality {m m' : M} {x x' : A} (f : m ⟶ m') (g : x ⟶ x') :
    (f ⊙ᵣₘ g) ≫ (aut m' x').hom = (aut m x).hom ≫ (f ⊙ᵣₘ g)
  /-- Compatibility with the action: `E_{m ⊙ᵣ x, y} = σ_{x,y}⁻¹ ∘ E_{m,y} ∘ σ_{y,x}⁻¹`. -/
  aut_action (m : M) (x y : A) :
    (aut (m ⊙ᵣ x) y).hom =
      (αᵣ m x y).inv ≫ m ⊴ᵣ (β_ y x).inv ≫ (αᵣ m y x).hom ≫ (aut m y).hom ⊵ᵣ x ≫
        (αᵣ m y x).inv ≫ m ⊴ᵣ (β_ x y).inv ≫ (αᵣ m x y).hom
  /-- Compatibility with the tensor product:
  `E_{m, x ⊗ y} = E_{m,x} ∘ E_{m ⊙ᵣ x, y} ∘ σ_{y,x} ∘ σ_{x,y}`. -/
  aut_tensor (m : M) (x y : A) :
    (aut m (x ⊗ y)).hom =
      m ⊴ᵣ (β_ x y).hom ≫ m ⊴ᵣ (β_ y x).hom ≫ (αᵣ m x y).hom ≫ (aut (m ⊙ᵣ x) y).hom ≫
        (aut m x).hom ⊵ᵣ y ≫ (αᵣ m x y).inv

end TensorCat
