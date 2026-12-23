import Canon.TensorCat.ComponentCategory
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Algebra objects of the diagonal components of a monoidal category

A direct summand `U` of the unit object of a monoidal category `C` cuts out a diagonal
component of `C`, a monoidal category with unit object `U`. An algebra object of `C` whose
underlying object lies in this component is an algebra object of the component.

* `Published2.ComponentAlgebra.monObj R A`: its structure of an algebra object.
-/

namespace Published2.ComponentAlgebra

open CategoryTheory MonoidalCategory MonObj TensorCat

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {U : C}

/-- Let `U` be a direct summand of the unit object `𝟙` of a monoidal category `C`, and let `A` be
an algebra object of `C` whose underlying object lies in the diagonal component cut out by `U`.
Then `A` is an algebra object of this component, which is a monoidal category with the tensor
product of `C` and the unit object `U`: the multiplication `A ⊗ A ⟶ A` is that of `A`, and the
unit `U ⟶ A` is the inclusion of `U` into `𝟙`, followed by the unit `𝟙 ⟶ A` of `A`.

Convention: the summand is a retract `R` of `𝟙`, and its component consists of the objects on which the idempotent `R.r ≫ R.i` acts as the identity on both sides; algebras are Mathlib's monoid objects; the source has a multitensor category and the image of a primitive idempotent of `End 𝟙`, neither needed here.

See more: standard notion (algebra objects of the component categories of a multitensor category;
egno-tensor-categories p.86 for these) -/
@[instance_reducible]
def monObj (R : Retract U (𝟙_ C))
    (A : (componentSubcategory (R.r ≫ R.i) (R.r ≫ R.i)).FullSubcategory) [MonObj A.obj] :
    MonObj A where
  one := ObjectProperty.homMk (R.i ≫ η[A.obj])
  mul := ObjectProperty.homMk μ[A.obj]
  one_mul := ObjectProperty.hom_ext _ (by
    change (R.i ≫ η[A.obj]) ▷ A.obj ≫ μ[A.obj] = R.i ▷ A.obj ≫ (λ_ A.obj).hom
    rw [comp_whiskerRight, Category.assoc, MonObj.one_mul])
  mul_one := ObjectProperty.hom_ext _ (by
    change A.obj ◁ (R.i ≫ η[A.obj]) ≫ μ[A.obj] = A.obj ◁ R.i ≫ (ρ_ A.obj).hom
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, MonObj.mul_one])
  mul_assoc := ObjectProperty.hom_ext _ (MonObj.mul_assoc A.obj)

end Published2.ComponentAlgebra
