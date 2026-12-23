import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Maps between right derived functors

A map of additive functors induces a map of their right derived functors on bounded below derived
categories.
-/

open CategoryTheory

noncomputable section

namespace WebsterWilliamson

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- The map of functors on bounded below complexes up to homotopy that a map of additive functors
induces. -/
def homotopyMap {F G : A ⥤ B} [F.Additive] [G.Additive] (τ : F ⟶ G) :
    F.mapHomotopyCategoryPlus ⟶ G.mapHomotopyCategoryPlus where
  app K := ObjectProperty.homMk ((NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)).app K.obj)
  naturality _ _ f := ObjectProperty.hom_ext _
    ((NatTrans.mapHomotopyCategory τ (ComplexShape.up ℤ)).naturality f.hom)

variable [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A]

/-- The map of right derived functors that a map of additive functors induces. -/
def derivedMap {F G : A ⥤ B} [F.Additive] [G.Additive] (τ : F ⟶ G) :
    F.rightDerivedFunctorPlus ⟶ G.rightDerivedFunctorPlus :=
  Functor.rightDerivedNatTrans _ _ F.rightDerivedFunctorPlusUnit G.rightDerivedFunctorPlusUnit
    (HomotopyCategory.Plus.quasiIso A)
    (Functor.whiskerRight (homotopyMap τ) DerivedCategory.Plus.Qh)

end WebsterWilliamson
