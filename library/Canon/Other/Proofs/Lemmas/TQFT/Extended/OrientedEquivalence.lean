import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ModelCircle
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Reach

/-!
# Evaluation at points and elbows is an equivalence

The points of both signs with the elbows between them are a model of the oriented presentation in
bordisms. Given coherence, evaluation in this model is an equivalence of symmetric monoidal
bicategories.

## Main results

* `Bord2.Oriented.isEquivalence_evalHomomorphism`.
-/

noncomputable section

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation

/-- Evaluation at points and elbows is an equivalence, given coherence. -/
theorem isEquivalence_evalHomomorphism (hcoh : CuspCoherence) :
    (Free.evalHomomorphism pointModel).IsEquivalence := by
  have : ConnectedSpace (MooreBordism.closedManifold
      ((Free.endEval pointModel).obj presentedCircle)).carrier :=
    connectedSpace_circle_pointCellData 1
  have hobj : ∀ x, Nonempty ((pointModel.obj x).DiffeoRep (BordismPoints.point (pointSign x))) := by
    rintro (_ | _)
    · exact ⟨BordismPoints.DiffeoRep.refl _⟩
    · exact ⟨BordismPoints.DiffeoRep.refl _⟩
  exact isEquivalence_of_unit _ (exists_obj_areEquivalentObjects pointModel hobj)
    (exists_map_iso pointModel hobj (isArcs_coevaluation 1)
      (isArcs_evaluation 1))
    fun x => bijective_evalCell_unit pointModel hcoh x

end Canon.Bord2.Oriented
