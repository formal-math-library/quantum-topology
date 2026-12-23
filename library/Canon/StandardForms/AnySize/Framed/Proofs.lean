import Canon.StandardForms.AnySize.Framed.Proofs.Constancy
import Canon.StandardForms.AnySize.Framed.Statements

/-!
# The cobordism hypothesis for framed bordisms, for targets of any size: proof

Each clause is decided on small pieces of the target, which are lifts of small targets, where the
framed cobordism hypothesis is proved.

## Main results

* `StandardForms.AnySize.cobordism_hypothesis_framed_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat HigherBord CobordismLurie
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The framed cobordism hypothesis for targets of any size.**

Route: Lurie states Theorem 2.4.6 and deduces arbitrary targets by Remark 2.4.8; for small
targets both are `HigherBord.cobordism_hypothesis_framed_proved`, and the theorem of Ayala and
Francis for targets with duals is its second part, their route by factorization homology not
being used.  Departure: the sources say nothing of the size of the target; targets of any universe
are reduced to small pieces by `CobordismLurie.AnyUniverse.isEssentiallyConstant_liftedFramedTheories`,
`CobordismLurie.AnyUniverse.exists_equivalence_liftedEvalPoint` and
`CobordismLurie.AnyUniverse.isWeakEquivalence_liftedEvalPoint`, and, in every dimension including
zero, by `isEssentiallyConstant_liftedFramedTheories_of_hasDuals`. -/
theorem cobordism_hypothesis_framed_proved (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C) :
    (1 ≤ n →
      IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) ∧
        ∃ φ : (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C).core ⟶
            (fullyDualizableCore C hC : SSet.{w}),
          φ ≫ (fullyDualizableCore C hC).ι = liftedEvalPoint n C ∧ IsWeakEquivalence φ) ∧
    (HasDuals C →
      IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (PBordFrGamma n n)) C) ∧
        IsWeakEquivalence (liftedEvalPoint n C)) :=
  ⟨fun hn => ⟨isEssentiallyConstant_liftedFramedTheories hn hC,
      exists_equivalence_liftedEvalPoint hn hC⟩,
    fun hd => ⟨isEssentiallyConstant_liftedFramedTheories_of_hasDuals hC hd,
      isWeakEquivalence_liftedEvalPoint hC hd⟩⟩

end StandardForms.AnySize
