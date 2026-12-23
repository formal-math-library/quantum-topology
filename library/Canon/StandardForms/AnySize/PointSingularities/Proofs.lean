import Canon.StandardForms.AnySize.OneSingularity.Proofs
import Canon.StandardForms.AnySize.PointSingularities.Statements

/-!
# The cobordism hypothesis with cone points, for targets of any size: proof

## Main results

* `StandardForms.AnySize.point_singularities_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie CobordismSingularities

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis with cone points, for targets of any size.**

Route: the source states only the theorem of any codimension; this is the case of codimension equal
to the dimension, by `one_singularity_proved`. -/
theorem point_singularities_proved {n : ℕ} (Y : Link (n + 1) (Fin.last n))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} Y.datum.bord) C) ∧
      IsWeakEquivalence (liftedEvalLinkPairs Y C) :=
  one_singularity_proved Y C hC hD

end StandardForms.AnySize
