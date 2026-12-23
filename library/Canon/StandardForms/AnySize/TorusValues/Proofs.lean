import Canon.Bordism.Higher.ClosedOneMorphism.Proofs
import Canon.Lemmas.StandardForms.AnySize.Proofs.InvertiblePieces
import Canon.StandardForms.AnySize.TorusValues.Statements

/-!
# Invertible torus values imply invertibility, for targets of any size: proof

This is the detection of invertibility by tori, which holds for targets of any universe.

## Main results

* `StandardForms.AnySize.invertible_of_torus_values_proved`: the theorem.
-/

universe w

open CategoryTheory Bundle HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **An invertible torus value implies invertibility, for targets of any size** (Schommer-Pries).

Route: this is `HigherBord.isInvertibleTheory_of_hasInvertibleTorusValues_proved`, whose route is
given there. -/
theorem invertible_of_torus_values_proved {k : ℕ} (hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    (hd : 2 ≤ k ∨ IsSpherophilic (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E
      (1 + k) (1 + 1))) C).Obj)
    (hZ : HasInvertibleTorusValues hC Z) :
    symmMonoidalFun.IsInvertibleTheory Z :=
  isInvertibleTheory_of_hasInvertibleTorusValues_proved hk ξ hd hC Z hZ

end StandardForms.AnySize
