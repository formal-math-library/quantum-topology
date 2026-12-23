import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# The linearised pentagon

Let `C` be a preadditive monoidal category with associator `α`. A family of morphisms
`a X Y Z : (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)` is a first order change of the associator: one replaces `α` by
`α + ε a` with `ε² = 0`. The two sides of the pentagon for `α + ε a` then differ by `ε` times the
coboundary of `a`, so that `α + ε a` satisfies the pentagon exactly when `a` is a `3`-cocycle.

## Main definitions

* `Published.TensorCategory.pentagonCoboundary a`: the coboundary of `a`, the difference of the two
  sides of the pentagon to first order.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace Published.TensorCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The **linearised pentagon** of a first order change `a` of the associator `α` of a preadditive
monoidal category: the coboundary of the `3`-cochain `a`, a family of morphisms from
`((W ⊗ X) ⊗ Y) ⊗ Z` to `W ⊗ (X ⊗ (Y ⊗ Z))`. It has one term for each of the five sides of the
pentagon, in which `a` takes the place of `α` on that side and `α` stays on the others; the three
sides that pass through `(W ⊗ (X ⊗ Y)) ⊗ Z` count positively and the two others negatively. It
vanishes exactly when `α + ε a`, with `ε² = 0`, satisfies the pentagon.

See more: crane-yetter-deformations-tensor-categories p.4; crane-yetter-deformations-tensor-categories p.3
Convention: the coboundary is defined for every family of morphisms; the cochains of the source are the natural families. -/
def pentagonCoboundary (a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)) (W X Y Z : C) :
    ((W ⊗ X) ⊗ Y) ⊗ Z ⟶ W ⊗ (X ⊗ (Y ⊗ Z)) :=
  (α_ W X Y).hom ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ a X Y Z -
    a (W ⊗ X) Y Z ≫ (α_ W X (Y ⊗ Z)).hom +
    (α_ W X Y).hom ▷ Z ≫ a W (X ⊗ Y) Z ≫ W ◁ (α_ X Y Z).hom -
    (α_ (W ⊗ X) Y Z).hom ≫ a W X (Y ⊗ Z) +
    a W X Y ▷ Z ≫ (α_ W (X ⊗ Y) Z).hom ≫ W ◁ (α_ X Y Z).hom

end Published.TensorCategory
