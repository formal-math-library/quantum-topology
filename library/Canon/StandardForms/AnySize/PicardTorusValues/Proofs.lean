import Canon.Lemmas.StandardForms.AnySize.Proofs.PicardValues
import Canon.StandardForms.AnySize.PicardTorusValues.Statements

/-!
# Invertible theories have invertible torus values, for targets of any size: proof

A functor that factors, up to equivalence, through the maximal Picard subgroupoid of its target has
invertible values at all 1-morphisms, so in particular at the tori.

## Main results

* `StandardForms.AnySize.torus_values_of_invertible_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **Invertible once-extended field theories have invertible torus values, for targets of any
size** (Schommer-Pries, the easy direction of torus detection).

Route: the source proves only the converse direction and passes over this one in silence.  Here a
theory that factors, up to equivalence, through the maximal Picard subgroupoid has invertible values
at all 1-morphisms (`StandardForms.AnySize.isInvertible_evalAt_of_factorsThroughPicard`), and the
tori are among them. -/
theorem torus_values_of_invertible_proved {k : ℕ} (_hk : 1 ≤ k)
    (ξ : TangentialType (1 + k))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (1 + 1)} (hC : IsSymmetricMonoidalComplete C)
    (Z : (symmMonoidalFun (liftGamma.{w} (PBordStrGamma (EuclideanSpace ℝ (Fin (1 + k))) ξ.bundle.E
      (1 + k) (1 + 1))) C).Obj)
    (hZ : symmMonoidalFun.FactorsThroughPicard Z) :
    HasInvertibleTorusValues hC Z :=
  fun p _ _ _ => isInvertible_evalAt_of_factorsThroughPicard hC hZ (ULift.up p)

end StandardForms.AnySize
