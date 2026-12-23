import Canon.Lemmas.TensorCat.DoubleDualUnit
import Canon.TensorCat.Basic
import Canon.TensorCat.Pivotal
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# The Drinfeld cocentre of a fusion category

The Drinfeld centre of a monoidal category `C` consists of the objects `X` of `C` with
isomorphisms `X ⊗ Y ≅ Y ⊗ X`, natural in `Y` and compatible with the tensor product.  In the
Drinfeld cocentre the isomorphisms go to `Yᘁᘁ ⊗ X` instead, where `Yᘁᘁ` is the double dual of
`Y`: it is the centre of `C` twisted by the double dual functor.

* `TensorCat.DrinfeldCocenter.TwistedHalfBraiding X`: the twisted half-braidings of an object
  `X`, the families of isomorphisms with the property
  `TensorCat.DrinfeldCocenter.IsTwistedHalfBraiding`.
* `TensorCat.DrinfeldCocenter.ofRigid C`: the category of the objects of `C` with a twisted
  half-braiding, for every monoidal category `C` with right duals: an object of Mathlib's
  category `Cat` of categories, which carries the objects, the morphisms, the identities and
  the composition.
* `TensorCat.DrinfeldCocenter k C`: the cocentre of a fusion category `C` over a field `k`,
  which is this category.
* `TensorCat.DrinfeldCocenter.forget`: the functor to `C` that forgets the twisted
  half-braiding; `halfBraiding` is the twisted half-braiding of an object, and `mk` makes an
  object from its parts.

The duals are Mathlib's right duals `Yᘁ`, with evaluation `Yᘁ ⊗ Y ⟶ 𝟙`; the double dual of a
morphism `f` is `fᘁᘁ`.  The comparisons `(Y ⊗ Z)ᘁᘁ ⟶ Yᘁᘁ ⊗ Zᘁᘁ` and `𝟙ᘁᘁ ≅ 𝟙` that make the
double dual a monoidal functor are `CategoryTheory.doubleDualTensorHom` and
`TensorCat.doubleDualUnitIso`.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace DrinfeldCocenter

/-- A family of isomorphisms `β Y : X ⊗ Y ≅ Yᘁᘁ ⊗ X`, one for each object `Y`, is a twisted
half-braiding on `X` when it is natural in `Y`, its value at the unit object is the composite
`X ⊗ 𝟙 ≅ X ≅ 𝟙 ⊗ X ≅ 𝟙ᘁᘁ ⊗ X` of the unitors and the comparison of `𝟙ᘁᘁ` with `𝟙`, and its
value at `Y ⊗ Z` is the composite of its values at `Y` and at `Z`, through the associators,
followed by the comparison of `Yᘁᘁ ⊗ Zᘁᘁ` with `(Y ⊗ Z)ᘁᘁ`. -/
def IsTwistedHalfBraiding {X : C} (β : ∀ Y : C, X ⊗ Y ≅ ((Yᘁ : C)ᘁ : C) ⊗ X) : Prop :=
  (∀ ⦃Y Z : C⦄ (f : Y ⟶ Z), X ◁ f ≫ (β Z).hom = (β Y).hom ≫ (fᘁ)ᘁ ▷ X) ∧
    (β (𝟙_ C)).hom = (ρ_ X).hom ≫ (λ_ X).inv ≫ (doubleDualUnitIso C).inv ▷ X ∧
    ∀ Y Z : C, (β (Y ⊗ Z)).hom =
      (α_ X Y Z).inv ≫ (β Y).hom ▷ Z ≫ (α_ ((Yᘁ : C)ᘁ : C) X Z).hom ≫
        ((Yᘁ : C)ᘁ : C) ◁ (β Z).hom ≫ (α_ ((Yᘁ : C)ᘁ : C) ((Zᘁ : C)ᘁ : C) X).inv ≫
          inv (doubleDualTensorHom Y Z) ▷ X

/-- The twisted half-braidings on an object `X` of a monoidal category with right duals: the
families of isomorphisms `X ⊗ Y ≅ Yᘁᘁ ⊗ X` that are natural in `Y` and compatible with the unit
object and with the tensor product. -/
def TwistedHalfBraiding (X : C) : Type max u v :=
  {β : ∀ Y : C, X ⊗ Y ≅ ((Yᘁ : C)ᘁ : C) ⊗ X // IsTwistedHalfBraiding β}

/-- The category of the objects of a monoidal category `C` with right duals that carry a
twisted half-braiding, given as an object of Mathlib's category `Cat` of categories.  Its
objects are the pairs of an object `X` of `C` and a twisted half-braiding on `X`:
isomorphisms `γ_Y : X ⊗ Y ≅ Yᘁᘁ ⊗ X` to the tensor product with the double dual of `Y`,
natural in `Y`, such that `γ_𝟙` is the composite `X ⊗ 𝟙 ≅ X ≅ 𝟙 ⊗ X ≅ 𝟙ᘁᘁ ⊗ X` and
`γ_{Y ⊗ Z}` is the composite of `γ_Y ⊗ Z` and `Yᘁᘁ ⊗ γ_Z`, through the associators, followed
by the comparison `Yᘁᘁ ⊗ Zᘁᘁ ≅ (Y ⊗ Z)ᘁᘁ`.  Its morphisms from `(X, γ)` to `(X', γ')` are the
morphisms `f : X ⟶ X'` of `C` with `(f ⊗ Y) ≫ γ'_Y = γ_Y ≫ (Yᘁᘁ ⊗ f)` for all `Y`, and its
identities and composition are those of `C`. -/
def ofRigid (C : Type u) [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] :
    Cat.{v, max u v} :=
  @Cat.of ((X : C) × TwistedHalfBraiding X)
    { Hom := fun X Y => {f : X.1 ⟶ Y.1 // ∀ U : C,
        f ▷ U ≫ (Y.2.1 U).hom = (X.2.1 U).hom ≫ ((Uᘁ : C)ᘁ : C) ◁ f}
      id := fun X => ⟨𝟙 X.1, fun U => by simp⟩
      comp := fun f g => ⟨f.1 ≫ g.1, fun U => by
        rw [comp_whiskerRight, Category.assoc, g.2, ← Category.assoc, f.2]
        simp⟩
      id_comp := fun f => Subtype.ext (Category.id_comp f.1)
      comp_id := fun f => Subtype.ext (Category.comp_id f.1)
      assoc := fun f g h => Subtype.ext (Category.assoc f.1 g.1 h.1) }

end DrinfeldCocenter

/-- The Drinfeld cocentre of a fusion category `C` over a field `k`, with its chosen right
duals: a category, given as an object of Mathlib's category `Cat` of categories.  Its objects
are the pairs of an object `X` of `C` and a twisted half-braiding on `X`: isomorphisms
`γ_Y : X ⊗ Y ≅ Yᘁᘁ ⊗ X` to the tensor product with the double dual of `Y`, natural in `Y`,
such that `γ_𝟙` is the composite `X ⊗ 𝟙 ≅ X ≅ 𝟙 ⊗ X ≅ 𝟙ᘁᘁ ⊗ X` and `γ_{Y ⊗ Z}` is the
composite of `γ_Y ⊗ Z` and `Yᘁᘁ ⊗ γ_Z`, through the associators, followed by the comparison
`Yᘁᘁ ⊗ Zᘁᘁ ≅ (Y ⊗ Z)ᘁᘁ`.  Its morphisms from `(X, γ)` to `(X', γ')` are the morphisms
`f : X ⟶ X'` of `C` with `(f ⊗ Y) ≫ γ'_Y = γ_Y ≫ (Yᘁᘁ ⊗ f)` for all `Y`, and its identities
and composition are those of `C`.  It is the category `TensorCat.DrinfeldCocenter.ofRigid C`
of the underlying monoidal category with right duals.

See more: freed-teleman-gapped-boundary-3d p.6
See more: freed-teleman-gapped-boundary-3d p.6
Convention: the double dual is taken of the variable `Y` and is the dual of Mathlib's right dual, `(Yᘁ)ᘁ` with evaluation `Yᘁ ⊗ Y ⟶ 𝟙`, the double dual `Y**` of Etingof, Gelaki, Nikshych and Ostrik. -/
def DrinfeldCocenter (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [IsFusion k C] [RightRigidCategory C] :
    Cat.{v, max u v} :=
  DrinfeldCocenter.ofRigid C

namespace DrinfeldCocenter

variable (C) in
/-- The functor to `C`, from the category of the objects of `C` with a twisted half-braiding,
that forgets the twisted half-braiding. -/
def forget : ofRigid C ⥤ C where
  obj X := (show (X : C) × TwistedHalfBraiding X from X).1
  map f := f.1

/-- The twisted half-braiding of an object `X` with a twisted half-braiding at an object `U` of
`C`: the isomorphism `X ⊗ U ≅ Uᘁᘁ ⊗ X`, written on the underlying object of `X`. -/
def halfBraiding (X : ofRigid C) (U : C) :
    (forget C).obj X ⊗ U ≅ ((Uᘁ : C)ᘁ : C) ⊗ (forget C).obj X :=
  (show (X : C) × TwistedHalfBraiding X from X).2.1 U

/-- The object given by an object of `C` and a twisted half-braiding on it. -/
def mk (X : C) (γ : TwistedHalfBraiding X) : ofRigid C :=
  (⟨X, γ⟩ : (X : C) × TwistedHalfBraiding X)

end DrinfeldCocenter

end TensorCat

end
