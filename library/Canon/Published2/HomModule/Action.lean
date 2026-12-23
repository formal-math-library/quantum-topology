/-
The category of 1-morphisms between two objects as a module category.
-/
import Canon.Lemmas.Links2.HomModule.EndCat
import Canon.CategoryTheory.Monoidal.Module.SemisimpleCat

/-!
# The module categories `Hom(a, b)`

The 1-endomorphisms of an object `a` of a 2-category form a monoidal category under composition, and
they act on the 1-morphisms from `a` to an object `b` by composition.

## Main definitions

* `Published2.HomModule.precomp a b`: the action of `Hom(a, a)` on `Hom(a, b)`.
* `Published2.HomModule.homModule k a b`: the module category `Hom(a, b)` of a linear 2-category.
-/

namespace Published2.HomModule

open CategoryTheory MonoidalOpposite Bicategory

universe w w' v u

/-- The right action of the monoidal category `Hom(a, a)` on the category `Hom(a, b)`: a
1-endomorphism `f` of `a` sends `m : a ⟶ b` to `m ∘ f`. The tensor product of `Hom(a, a)` is
`f ⊗ g = f ∘ g`.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.29
Convention: for Mathlib `f ⊗ g` is `f` followed by `g`, so the acting category is the monoidal opposite. -/
@[instance_reducible]
def precomp {B : Type u} [Bicategory.{w', v} B] (a b : B) :
    MonoidalCategory.MonoidalRightAction (EndMonoidal a)ᴹᵒᵖ (a ⟶ b) where
  actionObj m f := unmop f ≫ m
  actionHomRight m _ _ η := Quiver.Hom.unmop η ▷ m
  actionHomLeft θ f := unmop f ◁ θ
  actionAssocIso m f g := α_ (unmop g) (unmop f) m
  actionUnitIso m := λ_ m
  actionHom_comp f₁ f₂ g₁ g₂ := by simp [Bicategory.whisker_exchange_assoc]
  actionAssocIso_hom_naturality {_ m c₁ _ c₃ _} f g h := by
    simpa using congrArg (unmop c₃ ◁ unmop c₁ ◁ f ≫ ·)
      (Bicategory.whisker_exchange (Quiver.Hom.unmop h) (Quiver.Hom.unmop g ▷ m)).symm

variable (k : Type w) [Field k] {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]

/-- The category `Hom(a, b)` of a linear 2-category, if it is finite semisimple, as a right module
category over `Hom(a, a)`, which acts by composition.

See more: douglas-reutter-fusion-2-categories-4-manifolds p.29
Convention: only `Hom(a, b)` is assumed to be finite semisimple, not the whole 2-category. -/
def homModule (a b : B) [TensorCat.IsFiniteAbelian k (a ⟶ b)] [TensorCat.IsSemisimple (a ⟶ b)] :
    SemisimpleModuleCat.{w', v} k (endCat k a) where
  carrier := a ⟶ b
  action := precomp a b
  isLinearRightAction :=
    letI : MonoidalCategory.MonoidalRightAction (endCat k a) (a ⟶ b) := precomp a b
    { add_actionHomLeft := fun f g c => LocallyLinear.whiskerLeft_add k (unmop c) f g
      smul_actionHomLeft := fun r _ _ f c => LocallyLinear.whiskerLeft_smul (unmop c) r f
      actionHomRight_add := fun m _ _ f g =>
        LocallyLinear.add_whiskerRight k (Quiver.Hom.unmop f) (Quiver.Hom.unmop g) m
      actionHomRight_smul := fun r m _ _ f =>
        LocallyLinear.smul_whiskerRight r (Quiver.Hom.unmop f) m }

end Published2.HomModule
