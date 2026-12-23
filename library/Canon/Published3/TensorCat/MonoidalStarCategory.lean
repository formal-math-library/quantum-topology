import Canon.TensorCat.Unitary

/-!
# Monoidal ∗-categories

A complex linear category with a dagger is a ∗-category. If it also has a tensor product, the two
structures may be compatible.

## Main definition

* `Published3.IsMonoidalStarCategory C`: the monoidal category `C` with its dagger is a monoidal
  ∗-category.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory TensorCat.DaggerCategory

/-- A complex linear category `C` with a dagger and a tensor product is a **monoidal ∗-category**
when the dagger of a tensor product of morphisms is the tensor product of their daggers, and the
associator and the two unitors are unitary: their daggers are their inverses. Positivity of the
dagger is not required, so `f† ∘ f` can vanish for a nonzero morphism `f`.

See more: kong-anyon-condensation-tensor p.42 -/
class IsMonoidalStarCategory (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [TensorCat.DaggerCategory C] : Prop where
  dagger_tensorHom {W X Y Z : C} (f : W ⟶ X) (g : Y ⟶ Z) :
    dagger (f ⊗ₘ g) = dagger f ⊗ₘ dagger g
  dagger_associator (X Y Z : C) : dagger (α_ X Y Z).hom = (α_ X Y Z).inv
  dagger_leftUnitor (X : C) : dagger (λ_ X).hom = (λ_ X).inv
  dagger_rightUnitor (X : C) : dagger (ρ_ X).hom = (ρ_ X).inv

end Published3
