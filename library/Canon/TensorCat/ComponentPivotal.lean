/-
The duals and pivotal structure that a pivotal category gives its diagonal components.
-/
import Canon.TensorCat.ComponentCategory
import Canon.TensorCat.Pivotal

/-!
# The pivotal structure of a component

A diagonal component of a pivotal category is closed under duals, and the evaluations, followed
into the summand of the unit, make it pivotal.

* `TensorCat.IsRestrictedPivotal R`: the duals and pivotal structure of the component are those
  of the ambient category.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {U : C} (R : Retract U (𝟙_ C))
  [RightRigidCategory (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]
  [PivotalCategoryB (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory]

/-- The chosen duals and the pivotal structure of the diagonal component of a summand `U` of the
unit are **restricted** from those of the pivotal category: an isomorphism identifies the dual of
`X` in the component with the dual of `X`, and carries the two evaluations there, followed by
`U ⟶ 𝟙`, to the evaluation of `X` and to the one that the pivotal isomorphism gives.

See more: kmrs-domain-walls-between p.26; kmrs-domain-walls-between p.28
Convention: the structures are compared and not constructed; for a retract the two equations determine them up to the unique isomorphism of duals. -/
def IsRestrictedPivotal : Prop :=
  ∀ X : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory,
    ∃ φ : (Xᘁ : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory).obj ≅
        (X.objᘁ : C),
      φ.hom ▷ X.obj ≫ ε_ X.obj (X.objᘁ : C) =
          (ε_ X (Xᘁ : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory)).hom ≫
            R.i ∧
        X.obj ◁ φ.hom ≫ (pivotalIso X.obj).hom ▷ (X.objᘁ : C) ≫
            ε_ (X.objᘁ : C) ((X.objᘁ : C)ᘁ : C) =
          ((pivotalIso X).hom ▷ (Xᘁ : (componentSubcategory (R.r ≫ R.i)
              (R.r ≫ R.i)).FullSubcategory) ≫
            ε_ (Xᘁ : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) _).hom ≫
              R.i

end TensorCat
