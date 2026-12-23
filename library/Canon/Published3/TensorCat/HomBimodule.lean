import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Bicategory.End

/-!
# The 1-morphisms of a bicategory as bimodule categories

In a bicategory the endomorphisms of an object form a monoidal category, and the 1-morphisms from
one object to another form a bimodule category over those of the two objects.

## Main definitions

* `Published3.homBimodule a b`: the bimodule category of the 1-morphisms from `a` to `b`.
* `Published3.homLeftAction a b`, `Published3.homRightAction a b`: the two actions.
-/

universe w v u

namespace Published3

open CategoryTheory Bicategory TensorCat
open MonoidalCategory (MonoidalLeftAction MonoidalRightAction)

variable {B : Type u} [Bicategory.{w, v} B]

/-- The endomorphisms of the object `a` of a bicategory act on the 1-morphisms from `a` to `b` by
composition: `x` takes `f` to `x ≫ f`. -/
@[implicit_reducible]
def homLeftAction (a b : B) : MonoidalLeftAction (a ⟶ a) (a ⟶ b) where
  actionObj x f := x ≫ f
  actionHomLeft η f := η ▷ f
  actionHomRight x _ _ η := x ◁ η
  actionAssocIso x y f := α_ x y f
  actionUnitIso f := λ_ f
  actionHom_comp _ _ _ _ := by simp [whisker_exchange_assoc]

/-- The endomorphisms of the object `b` of a bicategory act on the 1-morphisms from `a` to `b` by
composition: `y` takes `f` to `f ≫ y`. -/
@[implicit_reducible]
def homRightAction (a b : B) : MonoidalRightAction (b ⟶ b) (a ⟶ b) where
  actionObj f y := f ≫ y
  actionHomLeft η y := η ▷ y
  actionHomRight f _ _ η := f ◁ η
  actionAssocIso f x y := (α_ f x y).symm
  actionUnitIso f := ρ_ f
  actionHom_comp _ _ _ _ := by simp [whisker_exchange_assoc]

attribute [local instance] homLeftAction homRightAction

/-- The 1-morphisms from the object `a` to the object `b` of a bicategory form a bimodule category
over the endomorphisms of `a` and those of `b`: these act by composition on the two sides, and the
associators of the bicategory are those of the actions and the one between them.

See more: standard textbooks -/
@[implicit_reducible]
def homBimodule (a b : B) : BimoduleCategory (a ⟶ a) (b ⟶ b) (a ⟶ b) where
  middleAssocIso x f y := α_ x f y
  middleAssocIso_hom_naturality {x x' f f' y y'} η θ κ := by
    change ((η ▷ f ≫ x' ◁ θ) ▷ y ≫ (x' ≫ f') ◁ κ) ≫ (α_ x' f' y').hom =
      (α_ x f y).hom ≫ η ▷ (f ≫ y) ≫ x' ◁ (θ ▷ y ≫ f' ◁ κ)
    simp
  pentagon_left x y f z := pentagon x y f z
  pentagon_right x f y z := by
    change (α_ x f (y ≫ z)).hom ≫ x ◁ (α_ f y z).inv =
      (α_ (x ≫ f) y z).inv ≫ (α_ x f y).hom ▷ z ≫ (α_ x (f ≫ y) z).hom
    simp
  triangle_left f y := by
    change (α_ (𝟙 a) f y).hom ≫ (λ_ (f ≫ y)).hom = (λ_ f).hom ▷ y
    simp
  triangle_right x f := by
    change (α_ x f (𝟙 b)).hom ≫ x ◁ (ρ_ f).hom = (ρ_ (x ≫ f)).hom
    simp

end Published3
