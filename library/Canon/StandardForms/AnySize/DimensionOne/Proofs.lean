import Canon.StandardForms.AnySize.DimensionOne.Proofs.Dualizable
import Canon.StandardForms.AnySize.DimensionOne.Statements

/-!
# The framed cobordism hypothesis in dimension one, any size: proof

Each clause is decided on small pieces of the target, which are lifts of small targets, where the
framed cobordism hypothesis is proved.

## Main results

* `StandardForms.AnySize.cobordism_hypothesis_dimension_one_proved`: the theorem.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherBord CobordismLurie CobordismLow
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis in dimension one, for targets of any size.**

Route: Harpaz's Theorem 1.1 for small targets is inside
`HigherBord.cobordism_hypothesis_framed_proved` at n = 1, with the departures recorded at
`CobordismLow.cobordism_hypothesis_framed_dimension_one_proved`; the dualizable objects are
identified with the fully dualizable ones by
`CobordismLow.DualLink.dualizableCore_eq_fullyDualizableCore`.
Departure: the source says nothing of the size of the target; targets of any universe are reduced
to small pieces by `CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedFramedTheories` and,
through `exists_equivalence_dualizableCore` and `isDualizable_liftedEvalPoint`, by
`CobordismLurie.AnyUniverse.exists_equivalence_liftedEvalPoint`. -/
theorem cobordism_hypothesis_dimension_one_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (hC : IsSymmetricMonoidalComplete C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C) ∧
      (∀ Z : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).Obj,
        IsDualizable hC.1 ((liftedEvalPoint 1 C).app (op ⦋0⦌) Z)) ∧
      ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).core ⟶
          (dualizableCore hC : SSet.{w}),
        φ ≫ (dualizableCore hC).ι = liftedEvalPoint 1 C ∧ IsWeakEquivalence φ :=
  ⟨isEssentiallyConstant_liftedFramedTheories le_rfl hC, isDualizable_liftedEvalPoint hC,
    exists_equivalence_dualizableCore hC⟩

end StandardForms.AnySize
