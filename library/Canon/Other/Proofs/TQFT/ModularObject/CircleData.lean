import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism

/-!
# Five generators of the modular presentation

The circle, the pants, the cup and the 2-morphisms `β` and `θ` in a symmetric monoidal bicategory,
and their image under a symmetric monoidal homomorphism.

## Main definitions

* `Canon.CircleData`, `Canon.CircleData.map`.
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

noncomputable section

namespace Canon

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

variable (B : Type u₁) [Bicategory.{w₁, v₁} B] [SymmetricMonoidalBicategoryData B]

/-- An auxiliary bundle of five of the generators of the modular presentation: the circle, the
pants, the cup, and the 2-morphisms `β` and `θ`, with `β` from the pants to the exchange followed
by the pants. It is no presentation: the other generators are those of `ModularObjectData`, and no
relation is imposed.

-/
structure CircleData where
  /-- The circle. -/
  obj : B
  /-- The pair of pants. -/
  pants : tensorObj obj obj ⟶ obj
  /-- The cup, from the unit object. -/
  cup : unit ⟶ obj
  /-- `β`, the braiding of the pants. -/
  beta : pants ⟶ SymmetricMonoidalBicategoryData.braiding obj obj ≫ pants
  /-- `θ`, the twist. -/
  theta : 𝟙 obj ⟶ 𝟙 obj

variable {B} {B' : Type u₂} [Bicategory.{w₂, v₂} B'] [SymmetricMonoidalBicategoryData B']

/-- The image of the five generators under a symmetric monoidal homomorphism: the pants and the
cup are preceded by the comparisons of tensor products and units, `β` is followed by the cell
comparing the two braidings, and `θ` is conjugated by the cell comparing the identities. -/
def CircleData.map (c : CircleData B) (H : SymmetricMonoidalHomomorphismData B B') :
    CircleData B' where
  obj := H.obj c.obj
  pants := (H.tensorComparison c.obj c.obj).hom ≫ H.map c.pants
  cup := H.unitComparison.hom ≫ H.map c.cup
  beta :=
    (H.tensorComparison c.obj c.obj).hom ◁
        (H.map₂ c.beta ≫ (H.mapComp _ _).hom) ≫ (Bicategory.associator _ _ _).inv ≫
      (H.braidingCell c.obj c.obj).hom ▷ H.map c.pants ≫ (Bicategory.associator _ _ _).hom
  theta := (H.mapId c.obj).inv ≫ H.map₂ c.theta ≫ (H.mapId c.obj).hom

end Canon

end
