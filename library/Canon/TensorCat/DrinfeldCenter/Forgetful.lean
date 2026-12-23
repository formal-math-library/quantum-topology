import Canon.TensorCat.DrinfeldCenter
import Canon.CategoryTheory.Monoidal.StrongMonoidalFunctor

/-!
# The forgetful tensor functor from the Drinfeld centre

Forgetting the half-braiding of an object of the Drinfeld centre `Z(C)` of a monoidal category
`C` is a tensor functor `Z(C) → C`.

## Main definition

* `TensorCat.DrinfeldCenter.forgetful C`: the strong monoidal functor from `DrinfeldCenter C` to
  `C` that sends an object of the centre to its underlying object and a morphism of the centre to
  its underlying morphism; its structure isomorphisms are identities.

The functor `TensorCat.DrinfeldCenter.forget C`, on which the linear structure of the centre is
built, is its underlying functor, with the same tensor structure; the tests of this file prove
it.
-/

namespace TensorCat.DrinfeldCenter

open CategoryTheory MonoidalCategory

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

/-- The *forgetful tensor functor* `Z(C) → C` from the Drinfeld centre of a monoidal category
`C`: the strong monoidal functor that sends an object of the centre, an object `X` of `C` with a
half-braiding, to `X`, and a morphism of the centre to the same morphism of `C`. Its structure
isomorphisms `𝟙 ≅ F 𝟙` and `F X ⊗ F Y ≅ F (X ⊗ Y)` are identities.

Convention: the half-braiding of an object of `DrinfeldCenter C` is stored as isomorphisms `X ⊗ U ≅ U ⊗ X`; a family `U ⊗ X ≅ X ⊗ U` is the family of their inverses. A fusion category is a case of `C`; no finiteness or linearity is used.

See more: dgno-braided-fusion-i p.16
See more: egno-tensor-categories p.180 -/
noncomputable def forgetful : StrongMonoidalFunctor (DrinfeldCenter C) C where
  obj X := X.1
  map f := f.f
  core :=
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
      associativity := fun X Y Z => by
        change 𝟙 (X.1 ⊗ Y.1) ▷ Z.1 ≫ 𝟙 _ ≫ (α_ X.1 Y.1 Z.1).hom =
          (α_ X.1 Y.1 Z.1).hom ≫ X.1 ◁ 𝟙 (Y.1 ⊗ Z.1) ≫ 𝟙 _
        simp
      left_unitality := fun X => by
        change (λ_ X.1).hom = 𝟙 (𝟙_ C) ▷ X.1 ≫ 𝟙 _ ≫ (λ_ X.1).hom
        simp
      right_unitality := fun X => by
        change (ρ_ X.1).hom = X.1 ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.1).hom
        simp }

end TensorCat.DrinfeldCenter
