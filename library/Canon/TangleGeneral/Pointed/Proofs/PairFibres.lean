import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power
import Canon.TangleGeneral.Local.Proofs.CellPushout
import Canon.TangleGeneral.Pointed.Proofs.Fibrewise

/-!
# Constant maps as points of spaces of maps

The constant map at an object is a point of the space of maps into the injective replacement.

## Main definitions

* `TangleGeneral.Pointed.constPoint`: this point.
-/

universe u

open CategoryTheory Simplicial Opposite Limits HomotopicalAlgebra HigherCat
open SSet.modelCategoryQuillen
open CartesianMonoidalCategory (toUnit)
open Canon (mapSpace componentsSubcomplex)

noncomputable section

namespace TangleGeneral.Pointed

variable {N : ℕ}

/-- The constant map at an object in the maps into the cobar construction. -/
abbrev constPoint (A₀ : NUpleSimplicialSpace.{u} N) (C : NUpleSimplicialSpace.{u} N)
    (x : C.Obj) : Δ[0] ⟶ mapSpace A₀ (Canon.InjectiveReplacement.obj C) :=
  SSet.const ((HigherCat.Bridge.coherentNatIso A₀ C).hom.app _
    (coherentNat.ofNatTrans (A₀.constAt x)))

end TangleGeneral.Pointed
