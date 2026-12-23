import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FramedTheories
import Canon.StandardForms.AnySize.GeneralOne.Statements

/-!
# The general form of the framed cobordism hypothesis at `n = 1`, any size: proof

Each clause is decided on small pieces of the target, which are lifts of small targets, where the
framed cobordism hypothesis is proved.

## Main results

* `StandardForms.AnySize.cobordism_hypothesis_general_one_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis, general form at `n = 1`, for targets of any size.**

Route: Lurie's Theorem 2.4.6 with Remark 2.4.8 at n = 1, for small targets
`HigherBord.cobordism_hypothesis_framed_proved`, which at n = 1 rests on Harpaz's proof.
Departure: the source says nothing of the size of the target; targets of any universe are reduced
to small pieces by `CobordismLurie.AnyUniverse.exists_equivalence_liftedEvalPoint`,
`CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedFramedTheories` and
`CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalPoint`. -/
theorem cobordism_hypothesis_general_one_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 1) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C) ∧
      ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C).core ⟶
          (fullyDualizableCore C hC : SSet.{w}),
        φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint 1 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 1 1)) C) ∧
        IsWeakEquivalence (liftedEvalPoint 1 C)) :=
  ⟨⟨isEssentiallyConstant_liftedFramedTheories le_rfl hC,
      exists_equivalence_liftedEvalPoint le_rfl hC⟩,
    fun hd => ⟨isEssentiallyConstant_liftedFramedTheories le_rfl hC,
      isWeakEquivalence_liftedEvalPoint hC hd⟩⟩

end StandardForms.AnySize
