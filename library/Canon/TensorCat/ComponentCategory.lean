import Canon.Lemmas.TensorCat.Component
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The diagonal components of a monoidal category as monoidal categories

For a direct summand `U` of the unit object of a monoidal category `C`, with inclusion `i`,
retraction `r` and idempotent `p = r ≫ i`, the diagonal component `C_pp` is closed under the
tensor product of `C` but does not contain the unit object of `C` (unless `p` is the
identity). It is a monoidal category with unit object `U`.

* `TensorCat.componentMonoidalCategory R`: the monoidal structure of the diagonal component
  of the retract `R` of the unit object.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The diagonal component `C_pp` of a monoidal category `C` as a monoidal category, for a
direct summand `U` of the unit object given as a retract `R` (inclusion `R.i : U ⟶ 𝟙_ C`,
retraction `R.r : 𝟙_ C ⟶ U`) with idempotent `p = R.r ≫ R.i`.

The tensor product of objects and of morphisms and the associativity constraint are those
of `C`. The unit object is `U`, and the unit constraints `U ⊗ X ≅ X` and `X ⊗ U ≅ X` are
those of `C` composed with the inclusion of `U` into the unit object of `C`; their inverses
use the retraction.

Convention: the component is the full subcategory on `componentSubcategory p p` for `p = R.r ≫ R.i`, with Mathlib's category structure on a full subcategory; the summand `𝟙ᵢ` of the unit is given as a retract rather than as the image of a primitive idempotent.

See more: egno-tensor-categories p.86 -/
instance componentMonoidalCategory {U : C} (R : Retract U (𝟙_ C)) :
    MonoidalCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory where
  tensorObj X Y := ⟨X.obj ⊗ Y.obj, componentSubcategory_tensor X.property Y.property⟩
  whiskerLeft X _ _ f := ObjectProperty.homMk (X.obj ◁ f.hom)
  whiskerRight f Y := ObjectProperty.homMk (f.hom ▷ Y.obj)
  tensorHom f g := ObjectProperty.homMk (f.hom ⊗ₘ g.hom)
  tensorUnit := ⟨U, componentSubcategory_retract R⟩
  associator X Y Z := ObjectProperty.isoMk _ (α_ X.obj Y.obj Z.obj)
  leftUnitor X := ObjectProperty.isoMk _
    ⟨R.i ▷ X.obj ≫ (λ_ X.obj).hom, (λ_ X.obj).inv ≫ R.r ▷ X.obj,
      componentSubcategory_leftUnitor_hom_inv R X.obj,
      componentSubcategory_leftUnitor_inv_hom R X.property⟩
  rightUnitor X := ObjectProperty.isoMk _
    ⟨X.obj ◁ R.i ≫ (ρ_ X.obj).hom, (ρ_ X.obj).inv ≫ X.obj ◁ R.r,
      componentSubcategory_rightUnitor_hom_inv R X.obj,
      componentSubcategory_rightUnitor_inv_hom R X.property⟩
  tensorHom_def f g := ObjectProperty.hom_ext _ (tensorHom_def f.hom g.hom)
  id_tensorHom_id X Y := ObjectProperty.hom_ext _ (id_tensorHom_id X.obj Y.obj)
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ :=
    ObjectProperty.hom_ext _ (tensorHom_comp_tensorHom f₁.hom f₂.hom g₁.hom g₂.hom)
  whiskerLeft_id X Y := ObjectProperty.hom_ext _ (MonoidalCategory.whiskerLeft_id X.obj Y.obj)
  id_whiskerRight X Y := ObjectProperty.hom_ext _ (id_whiskerRight X.obj Y.obj)
  associator_naturality f₁ f₂ f₃ :=
    ObjectProperty.hom_ext _ (associator_naturality f₁.hom f₂.hom f₃.hom)
  leftUnitor_naturality {X Y} f := ObjectProperty.hom_ext _ (by
    change U ◁ f.hom ≫ R.i ▷ Y.obj ≫ (λ_ Y.obj).hom = (R.i ▷ X.obj ≫ (λ_ X.obj).hom) ≫ f.hom
    rw [whisker_exchange_assoc, leftUnitor_naturality, Category.assoc])
  rightUnitor_naturality {X Y} f := ObjectProperty.hom_ext _ (by
    change f.hom ▷ U ≫ Y.obj ◁ R.i ≫ (ρ_ Y.obj).hom = (X.obj ◁ R.i ≫ (ρ_ X.obj).hom) ≫ f.hom
    rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc])
  pentagon W X Y Z := ObjectProperty.hom_ext _ (pentagon W.obj X.obj Y.obj Z.obj)
  triangle X Y := ObjectProperty.hom_ext _ (by
    change (α_ X.obj U Y.obj).hom ≫ X.obj ◁ (R.i ▷ Y.obj ≫ (λ_ Y.obj).hom) =
      (X.obj ◁ R.i ≫ (ρ_ X.obj).hom) ▷ Y.obj
    rw [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, ← triangle,
      associator_naturality_middle_assoc])

end TensorCat
