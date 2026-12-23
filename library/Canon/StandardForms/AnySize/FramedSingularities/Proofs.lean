import Canon.CobordismSingularities.Proofs.CobordismHypothesis
import Canon.StandardForms.AnySize.FramedSingularities.Statements
import Canon.StandardForms.AnySize.Proofs.PairsReduction

/-!
# The cobordism hypothesis with framed singularities, any size: proof

Both clauses are decided on small pieces of the target, which are lifts of small targets with
duals, where the cobordism hypothesis with framed singularities is proved.

## Main results

* `StandardForms.AnySize.framed_singularities_proved`: the theorem.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismSingularities
open CobordismLurie.AnyUniverse

noncomputable section

namespace StandardForms.AnySize

-- The instance that the statement elaborates to; other imports would pick an equal one.
attribute [local instance 1100] CategoryTheory.CategoryStruct.toQuiver

/-- **The cobordism hypothesis with framed singularities, for targets of any size.**

Route: Lurie's Theorem 4.3.11 for framed data.  For small targets it is
`CobordismSingularities.cobordism_hypothesis_framed_singularities_proved`, whose docstring names
the lemma for each result that the source's proof cites.  Departure: the source says nothing of the
size of the target; targets of any universe are reduced to small pieces with duals by
`CobordismLurie.AnyUniverse.exists_small_piece`, which decide the first clause by
`CobordismLurie.AnyUniverse.isEssentiallyConstant_of_subDiagrams` and the second by
`isWeakEquivalence_pairs_of_small`. -/
theorem framed_singularities_proved {n k : ℕ} (X : SingularityDatum n (k + 1))
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} X.bord) C) ∧
      IsWeakEquivalence (liftedEvalPairs X C) := by
  have small := fun Z hZ (hd : HasDuals C → HasDuals Z) =>
    cobordism_hypothesis_framed_singularities_proved X Z hZ (hd hD)
  refine ⟨isEssentiallyConstant_of_subDiagrams (isSmallDiagram_liftGamma _)
    (hasKanLevels_of_complete hC) fun T hT => ?_, ?_⟩
  · obtain ⟨Y, Z, e, hle, hY, hZ, hd⟩ := exists_small_piece hC T hT
    exact ⟨Y, hle, hY, isEssentiallyConstant_of_iso e.hom
      (isEssentiallyConstant_liftGamma (small Z hZ hd).1)⟩
  · exact isWeakEquivalence_pairs_of_small X.inclusion X.coneDirection
      (liftedEvalPairs_condition X) X.evalPairs_condition hC fun Z hZ hd => (small Z hZ hd).2

end StandardForms.AnySize
