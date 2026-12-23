/-
The homotopy 2-category of a dicategory object as a tricategory with one object.
-/
import Canon.Lemmas.StatementNotions.Dicategory.MonoidalBicategory
import Canon.Lemmas.StatementNotions.Tricategory.Indiscrete

/-!
# The delooping of the homotopy 2-category

A monoidal bicategory is a tricategory with one object. This file defines the tricategory that the
homotopy 2-category of a dicategory object in symmetric monoidal categories, with its tensor
product, is in this way.

## Main definitions

* `StatementNotions.HomotopyTwoCategory.delooping C`: the tricategory with one object whose 1-, 2- and
  3-morphisms are the objects, the 1-morphisms and the 2-morphisms of the homotopy 2-category.
-/

universe u v

noncomputable section

open CategoryTheory Bicategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory

namespace StatementNotions.HomotopyTwoCategory

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

/-- The **delooping** of the homotopy 2-category of a dicategory object `C` in symmetric monoidal
categories: the tricategory with one object whose bicategory of 1-, 2- and 3-morphisms is that
2-category. The composite of two 1-morphisms is their tensor product, with the identity the unit.

See more: schommer-pries-thesis-2d-extended-tqft p.110
Convention: 1-morphisms are composed in diagrammatic order, so `A` followed by `B` is `A ⊗ B`. -/
def delooping (C : Dicategory smc.{u, v}) : AlgebraicTricategory.{u, u, u, 0} where
  Obj := PUnit
  Hom _ _ := HomotopyTwoCategory C
  comp _ _ _ := tensor C
  id _ := Pseudofunctor.constPt (tensorUnit C)
  associator _ _ _ _ := (tensorAssociator C).associator
  leftUnitor _ _ := constantLeft (leftUnitor C)
  rightUnitor _ _ := constantRight (rightUnitor C)
  pentagonator := (pentagonator C).1
  pentagonator_naturality :=
    (indiscreteTricategory _ (monoidalBicategory C)).pentagonator_naturality
  middleUnit A B := ((middleTwoUnitor C).1 A B).symm
  middleUnit_naturality := (indiscreteTricategory _ (monoidalBicategory C)).middleUnit_naturality
  leftUnit A B := ((leftTwoUnitor C).1 A B).symm
  leftUnit_naturality := (indiscreteTricategory _ (monoidalBicategory C)).leftUnit_naturality
  rightUnit A B := ((rightTwoUnitor C).1 A B).symm
  rightUnit_naturality := (indiscreteTricategory _ (monoidalBicategory C)).rightUnit_naturality
  associahedron := (indiscreteTricategory _ (monoidalBicategory C)).associahedron
  unitPrisms := (indiscreteTricategory _ (monoidalBicategory C)).unitPrisms

end StatementNotions.HomotopyTwoCategory
