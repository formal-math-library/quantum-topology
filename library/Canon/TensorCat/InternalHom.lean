/-
Internal Homs in a category acted on by a monoidal category, and the algebra of internal
endomorphisms of an object.
-/
import Mathlib.CategoryTheory.Monoidal.Action.Basic
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Internal Homs in module categories

Let a monoidal category `C` act on a category `M` (Mathlib's `MonoidalLeftAction C M`, with the
module product `Z ⊙ₗ X`).  For two objects `X`, `Y` of `M` the morphisms `Z ⊙ₗ X ⟶ Y` form a
contravariant functor of `Z`; an object of `C` representing it is an internal Hom from `X` to
`Y`.  The morphism `obj ⊙ₗ X ⟶ Y` matched with the identity of the representing object is the
evaluation.  For an internal Hom from `X` to itself, evaluating twice after the associativity
constraint of the action gives a multiplication on the representing object, the unit constraint
gives a unit, and with them it is an algebra in `C`.

## Main definitions

* `TensorCat.InternalHom C X Y`: a representing object with its natural bijections.
* `TensorCat.InternalEnd C X`: an internal Hom from `X` to `X` with its algebra structure, a
  monoid object of `C`.

The evaluation, the multiplication `Hom(Y, Z) ⊗ Hom(X, Y) ⟶ Hom(X, Z)` of three internal Homs and
the unit morphism are `TensorCat.InternalHom.ev`, `TensorCat.InternalHom.comp` and
`TensorCat.InternalHom.unit` in `Canon.Lemmas.Ostrik.InternalHom`, with their calculus.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction

universe v₁ u₁ v₂ u₂

variable (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- An internal Hom from `X` to `Y`, for two objects `X`, `Y` of a category `M` on which the
monoidal category `C` acts: an object `obj` of `C` that represents the functor sending an object
`Z` of `C` to the set of morphisms `Z ⊙ₗ X ⟶ Y`, given with the representing bijections
`homEquiv Z` between the morphisms `Z ⊙ₗ X ⟶ Y` of `M` and the morphisms `Z ⟶ obj` of `C`, which
are natural in `Z`.  In Mathlib's terms the pair `(obj, homEquiv)` is a
`CategoryTheory.Functor.RepresentableBy` of that functor.

Convention: the structure is the data of a representation, its existence is not asserted; C is any monoidal category acting on any category; the bijections are bijections of sets natural in Z, and they are linear of themselves when the action is linear in Z.

See more: egno-tensor-categories p.164 -/
structure InternalHom (X Y : M) where
  obj : C
  homEquiv (Z : C) : (Z ⊙ₗ X ⟶ Y) ≃ (Z ⟶ obj)
  homEquiv_naturality : ∀ {Z Z' : C} (f : Z ⟶ Z') (g : Z' ⊙ₗ X ⟶ Y),
    homEquiv Z (f ⊵ₗ X ≫ g) = f ≫ homEquiv Z' g

/-- The algebra of internal endomorphisms of an object `X` of a category `M` on which the
monoidal category `C` acts: an internal Hom from `X` to `X` together with a structure of monoid
object on its object `obj`.  Write `ev : obj ⊙ₗ X ⟶ X` for the evaluation, the morphism that the
representing bijection matches with the identity of `obj`.  The multiplication `obj ⊗ obj ⟶ obj`
is the morphism matched with the composite of the associativity constraint
`(obj ⊗ obj) ⊙ₗ X ≅ obj ⊙ₗ (obj ⊙ₗ X)`, the evaluation acted on by `obj`, and the evaluation; the
unit `𝟙_ C ⟶ obj` is the morphism matched with the unit constraint `𝟙_ C ⊙ₗ X ≅ X`.

Convention: the monoid structure is a field, and the two equations determine it; associativity and the unit laws are those of a monoid object in Mathlib.

See more: egno-tensor-categories p.166 -/
structure InternalEnd (X : M) extends InternalHom C X X where
  monObj : MonObj obj
  mul_one_eq : monObj.mul = homEquiv (obj ⊗ obj)
        ((αₗ obj obj X).hom ≫ obj ⊴ₗ (homEquiv obj).symm (𝟙 obj) ≫
          (homEquiv obj).symm (𝟙 obj)) ∧
      monObj.one = homEquiv (𝟙_ C) (λₗ X).hom

variable {C}

/-- The object of an algebra of internal endomorphisms is a monoid object, by its field. -/
instance InternalEnd.instMonObj {X : M} (A : InternalEnd C X) : MonObj A.obj :=
  A.monObj

end TensorCat
