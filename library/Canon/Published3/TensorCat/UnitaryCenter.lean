import Canon.Lemmas.Links3.TensorCat.MonoidalStar
import Canon.TensorCat.DrinfeldCenter

/-!
# The unitary Drinfeld centre

In a monoidal ∗-category a half-braiding may consist of unitary isomorphisms. The objects of the
Drinfeld centre with such a half-braiding form the unitary Drinfeld centre, which is again a
∗-category.

## Main definitions

* `Published3.unitaryCenter C`: the unitary Drinfeld centre, as a property of the objects of the
  Drinfeld centre.
* `Published3.unitaryCenterAdjoint`: the unitary Drinfeld centre is a ∗-category with the adjoints
  of its morphisms.
-/

universe v u

namespace Published3

open CategoryTheory MonoidalCategory TensorCat DaggerCategory DrinfeldCenter

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

/-- The **unitary Drinfeld centre** of a monoidal ∗-category `C` consists of the objects `X` of the
Drinfeld centre with a unitary half-braiding: the dagger of each isomorphism `X ⊗ U ≅ U ⊗ X` of the
half-braiding is its inverse.

See more: muger-subfactors-categories-ii p.42
See more: lan-kong-wen-modular-extensions p.13 -/
def unitaryCenter : ObjectProperty (DrinfeldCenter C) := fun X =>
  ∀ U : C, dagger (halfBraiding X U).hom = (halfBraiding X U).inv

variable {C} [IsMonoidalStarCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]

/-- The unitary Drinfeld centre is a ∗-category. The **adjoint** of a morphism `f : X ⟶ Y` is the
dagger of the morphism of `C` that underlies `f`. It commutes with the half-braidings because they
are unitary.

See more: muger-subfactors-categories-ii p.42 -/
@[reducible]
noncomputable def unitaryCenterAdjoint : DaggerCategory (unitaryCenter C).FullSubcategory where
  dagger {X Y} :=
    { toFun := fun f => ObjectProperty.homMk <| homMk (dagger ((forget C).map f.hom)) fun U => by
        have h := congrArg (fun e => dagger e) (halfBraiding_comm f.hom U)
        simp only [dagger_comp, IsMonoidalStarCategory.dagger_whiskerLeft,
          IsMonoidalStarCategory.dagger_whiskerRight, X.property U, Y.property U] at h
        rw [← cancel_epi (halfBraiding Y.obj U).inv, reassoc_of% h, Iso.inv_hom_id,
          Category.comp_id, Iso.inv_hom_id_assoc]
      map_add' := fun f g => ObjectProperty.hom_ext _ <| hom_ext <|
        map_add dagger ((forget C).map f.hom) ((forget C).map g.hom)
      map_smul' := fun a f => ObjectProperty.hom_ext _ <| hom_ext <|
        map_smulₛₗ dagger a ((forget C).map f.hom) }
  dagger_comp f g := ObjectProperty.hom_ext _ <| hom_ext <|
    dagger_comp ((forget C).map f.hom) ((forget C).map g.hom)
  dagger_dagger f := ObjectProperty.hom_ext _ <| hom_ext <|
    dagger_dagger ((forget C).map f.hom)

end Published3
