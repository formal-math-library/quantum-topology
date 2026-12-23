import Canon.Other.Proofs.Category.Modular.Factors
import Canon.Other.Proofs.Category.SemisimpleLinearCategory.SymmetricMonoidalData
import Canon.Other.Proofs.TQFT.ModularObject
import Canon.Other.Proofs.TQFT.ModularObject.CircleData

/-!
# The category of a modular object in finite semisimple linear categories

In the bicategory of finite semisimple linear categories the circle of a modular object is a
category, the pants give it a product, the cup a unit object, and `α`, `ρ`, `λ`, `β` and `θ` give
natural transformations of the shape of an associator, unitors, a braiding and a twist. A category
with such structure is the category of the modular object when a linear equivalence to the
category of the circle carries its structure to these.

The product, unit, braiding and twist only involve five of the generators, the circle, pants, cup,
`β` and `θ` (`CircleData`).

## Main definitions

* `Canon.ModularObjectData.HasCategory`, with comparison data
  `Canon.ModularObjectData.CategoryIdentification`.
-/

universe w₁ v₁ u₁ u

noncomputable section

namespace Canon

open CategoryTheory Bicategory MonoidalCategory SemisimpleLinearCategory
  SymmetricMonoidalBicategoryData

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]

/-- The circle, pants, cup, `β` and `θ` of modular-object data; the associator, the unitors and
the other generators are forgotten. -/
abbrev ModularObjectData.toCircleData (d : ModularObjectData B) : CircleData B where
  obj := d.obj
  pants := d.pants
  cup := d.cup
  beta := d.beta
  theta := d.theta

variable {k : Type u} [Field k] [IsAlgClosed k]

namespace CircleData

variable (d : CircleData (SemisimpleLinearCategory.{u, u, u + 1} k))

/-- The product of the category of the circle: `X, Y` go to the value of the pants at `X ⊠ Y`. -/
def product : d.obj.carrier ⥤ d.obj.carrier ⥤ d.obj.carrier :=
  boxTimes d.obj d.obj ⋙ (Functor.whiskeringRight _ _ _).obj d.pants.functor

/-- The unit object of the category of the circle: the value of the cup at the line. -/
def unitObject : d.obj.carrier :=
  d.cup.functor.obj (vectLine k)

/-- The map `X Y ⟶ Y X` given by `β`. -/
def braidingMap (X Y : d.obj.carrier) : (d.product.obj X).obj Y ⟶ (d.product.obj Y).obj X :=
  d.beta.app (((boxTimes d.obj d.obj).obj X).obj Y) ≫
    d.pants.functor.map ((SemisimpleLinearCategory.braidingPairIso d.obj d.obj).hom.app (X, Y))

/-- The map `X ⟶ X` given by `θ`. -/
def twistMap (X : d.obj.carrier) : X ⟶ X :=
  d.theta.app X

end CircleData

namespace ModularObjectData

variable (d : ModularObjectData (SemisimpleLinearCategory.{u, u, u + 1} k))

/-- The map `(X Y) Z ⟶ X (Y Z)` given by `α`. -/
def associatorMap (X Y Z : d.obj.carrier) :
    (d.toCircleData.product.obj ((d.toCircleData.product.obj X).obj Y)).obj Z ⟶
      (d.toCircleData.product.obj X).obj ((d.toCircleData.product.obj Y).obj Z) :=
  d.pants.functor.map
      ((tensorHomPairIso d.pants (𝟙 d.obj)).inv.app (((boxTimes d.obj d.obj).obj X).obj Y, Z)) ≫
    d.alpha.app (((boxTimes _ d.obj).obj (((boxTimes d.obj d.obj).obj X).obj Y)).obj Z) ≫
    d.pants.functor.map
      ((SemisimpleLinearCategory.tensorHom (𝟙 d.obj) d.pants).functor.map
          ((associatorTripleIso d.obj d.obj d.obj).hom.app ((X, Y), Z)) ≫
        (tensorHomPairIso (𝟙 d.obj) d.pants).hom.app (X, ((boxTimes d.obj d.obj).obj Y).obj Z))

/-- The map `X I ⟶ X` given by `ρ`. -/
def rightUnitMap (X : d.obj.carrier) :
    (d.toCircleData.product.obj X).obj d.toCircleData.unitObject ⟶ X :=
  d.pants.functor.map ((tensorHomPairIso (𝟙 d.obj) d.cup).inv.app (X, vectLine k)) ≫
    d.rho.app X

/-- The map `I X ⟶ X` given by `λ`. -/
def leftUnitMap (X : d.obj.carrier) :
    (d.toCircleData.product.obj d.toCircleData.unitObject).obj X ⟶ X :=
  d.pants.functor.map
      ((tensorHomPairIso d.cup (𝟙 d.obj)).inv.app (vectLine k, X) ≫
        (SemisimpleLinearCategory.tensorHom d.cup (𝟙 d.obj)).functor.map
          ((SemisimpleLinearCategory.braidingPairIso d.obj (vect k)).inv.app (X, vectLine k))) ≫
    d.lambda.app X

/-- Comparison data behind `HasCategory`: a linear equivalence together with natural isomorphisms
comparing the two products and the two units, under which associator, unitors, braiding and twist
are the maps given by `α`, `λ`, `ρ`, `β` and `θ`.


-/
structure CategoryIdentification (C : MultimodularCat.{u, u, u + 1} k) where
  /-- The equivalence to the category of the circle. -/
  functor : C.carrier ⥤ d.obj.carrier
  [additive : functor.Additive]
  [linear : functor.Linear k]
  [isEquivalence : functor.IsEquivalence]
  /-- The product of two values is the value at the tensor product, naturally in both. -/
  productIso : functor.prod functor ⋙ Functor.uncurry.obj d.toCircleData.product ≅
    MonoidalCategory.tensor C.carrier ⋙ functor
  /-- The unit object is the value at the tensor unit. -/
  unitIso : d.toCircleData.unitObject ≅ functor.obj (𝟙_ C.carrier)
  braiding_eq : ∀ X Y : C.carrier,
    (productIso.app (X, Y)).hom ≫ functor.map (β_ X Y).hom =
      d.toCircleData.braidingMap (functor.obj X) (functor.obj Y) ≫ (productIso.app (Y, X)).hom
  twist_eq : ∀ X : C.carrier,
    functor.map (RibbonCategory.twist X).hom = d.toCircleData.twistMap (functor.obj X)
  associator_eq : ∀ X Y Z : C.carrier,
    (d.toCircleData.product.map (productIso.app (X, Y)).hom).app (functor.obj Z) ≫
        (productIso.app ((X ⊗ Y), Z)).hom ≫
        functor.map (α_ X Y Z).hom =
      d.associatorMap (functor.obj X) (functor.obj Y) (functor.obj Z) ≫
        (d.toCircleData.product.obj (functor.obj X)).map (productIso.app (Y, Z)).hom ≫
            (productIso.app (X, (Y ⊗ Z))).hom
  leftUnit_eq : ∀ X : C.carrier,
    (d.toCircleData.product.map unitIso.hom).app (functor.obj X) ≫
        (productIso.app ((𝟙_ C.carrier), X)).hom ≫
        functor.map (λ_ X).hom =
      d.leftUnitMap (functor.obj X)
  rightUnit_eq : ∀ X : C.carrier,
    (d.toCircleData.product.obj (functor.obj X)).map unitIso.hom ≫
        (productIso.app (X, (𝟙_ C.carrier))).hom ≫
        functor.map (ρ_ X).hom =
      d.rightUnitMap (functor.obj X)

instance {C : MultimodularCat.{u, u, u + 1} k} (i : d.CategoryIdentification C) :
    i.functor.Additive :=
  i.additive

instance {C : MultimodularCat.{u, u, u + 1} k} (i : d.CategoryIdentification C) :
    i.functor.Linear k :=
  i.linear

instance {C : MultimodularCat.{u, u, u + 1} k} (i : d.CategoryIdentification C) :
    i.functor.IsEquivalence :=
  i.isEquivalence

/-- The modular category `C` is the category of the circle of `d`: the value category of the
circle with the pants applied to `X ⊠ Y` as product, the cup applied to the line as unit, and
associator, unitors, braiding and twist given by `α`, `λ`, `ρ`, `β` and `θ`, up to a linear
equivalence carrying this structure to that of `C`.


-/
def HasCategory (C : MultimodularCat.{u, u, u + 1} k) : Prop :=
  Nonempty (d.CategoryIdentification C)

end ModularObjectData

end Canon
