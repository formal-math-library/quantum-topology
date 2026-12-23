import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.FramedTheories
import Canon.StandardForms.AnySize.DimensionThree.Statements

/-!
# The framed cobordism hypothesis in dimension three, any size: proof

Each clause is decided on small pieces of the target, which are lifts of small targets, where the
framed cobordism hypothesis is proved.

## Main results

* `StandardForms.AnySize.cobordism_hypothesis_dimension_three_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis in dimension three, for targets of any size.**

Route: Lurie's Theorem 2.4.6 with Remark 2.4.8 at n = 3, for small targets
`HigherBord.cobordism_hypothesis_framed_proved`, so one step of his induction over dimensions one
and two.
Departure: the source says nothing of the size of the target; targets of any universe are reduced
to small pieces by `CobordismLurie.AnyUniverse.exists_equivalence_liftedEvalPoint`,
`CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedFramedTheories` and
`CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalPoint`. -/
theorem cobordism_hypothesis_dimension_three_proved
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3) (hC : IsSymmetricMonoidalComplete C) :
    (IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) C) ∧
      ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) C).core ⟶
          (fullyDualizableCore C hC : SSet.{w}),
        φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint 3 C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma 3 3)) C) ∧
        IsWeakEquivalence (liftedEvalPoint 3 C)) :=
  have h3 : 1 ≤ 3 := Nat.le_add_left 1 2
  ⟨⟨isEssentiallyConstant_liftedFramedTheories h3 hC, exists_equivalence_liftedEvalPoint h3 hC⟩,
    fun hd => ⟨isEssentiallyConstant_liftedFramedTheories h3 hC,
      isWeakEquivalence_liftedEvalPoint hC hd⟩⟩

end StandardForms.AnySize
