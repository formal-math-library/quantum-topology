/-
The dagger of a full subcategory of a dagger category.
-/
import Canon.TensorCat.Unitary
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Full subcategories of dagger categories

A `∗`-category is a `ℂ`-linear category with a dagger.  If some of its objects are selected, by a
property `P`, all the morphisms between them form a `∗`-category again: the adjoint of a morphism
runs between the same two objects, so nothing has to be changed.

## Main definitions

* `Published2.DaggerSubcategory.full P`: the dagger of the full subcategory of the objects with
  the property `P`.
-/

universe v u

namespace Published2.DaggerSubcategory

open CategoryTheory TensorCat

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [DaggerCategory C]

/-- The full subcategory of a `∗`-category on the objects with the property `P` is a
`∗`-category: the adjoint of a morphism `f : X ⟶ Y` in it is the adjoint `f† : Y ⟶ X` in the
whole category.

See more: standard textbooks -/
@[instance_reducible]
def full (P : ObjectProperty C) : DaggerCategory P.FullSubcategory where
  dagger :=
    { toFun := fun f => ObjectProperty.homMk (DaggerCategory.dagger f.hom)
      map_add' := fun f g => ObjectProperty.hom_ext P (map_add DaggerCategory.dagger f.hom g.hom)
      map_smul' := fun a f =>
        ObjectProperty.hom_ext P (map_smulₛₗ DaggerCategory.dagger a f.hom) }
  dagger_comp f g := ObjectProperty.hom_ext P (DaggerCategory.dagger_comp f.hom g.hom)
  dagger_dagger f := ObjectProperty.hom_ext P (DaggerCategory.dagger_dagger f.hom)

end Published2.DaggerSubcategory
