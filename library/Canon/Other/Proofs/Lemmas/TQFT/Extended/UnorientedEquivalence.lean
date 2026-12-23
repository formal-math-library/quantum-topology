import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Evaluation
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.ModelCircle
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.UnorientedModel
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PresentationReduction
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Reach

/-!
# Evaluation at the unoriented point and elbows is an equivalence

Evaluation in the model of the point and elbows reaches every object and every 1-morphism out of
the unit and, by coherence, is bijective on the 2-morphisms out of the identity of the unit.
So it is an equivalence of symmetric monoidal bicategories.

## Main results

* `Bord2.Unoriented.isEquivalence_evalHomomorphism_of_bijective`.
* `Bord2.Unoriented.isEquivalence_evalHomomorphism`.
-/

noncomputable section

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation

/-- Evaluation at the point and elbows is an equivalence if it is bijective on the 2-morphisms out
of the identity of the unit. -/
theorem isEquivalence_evalHomomorphism_of_bijective
    (hend : ∀ x : (unit : presentation.Free) ⟶ unit, Function.Bijective
      ((Free.evalHomomorphism pointModel).map₂ :
        (𝟙 (unit : presentation.Free) ⟶ x) → _)) :
    (Free.evalHomomorphism pointModel).IsEquivalence :=
  have hobj : Nonempty ((pointModel.obj ()).DiffeoRep (BordismPoints.point PUnit.unit)) :=
    ⟨BordismPoints.DiffeoRep.refl _⟩
  isEquivalence_of_unit _ (exists_obj_areEquivalentObjects pointModel hobj)
    (exists_map_iso pointModel hobj (isArcs_coevaluation _) (isArcs_evaluation _)) hend

/-- Evaluation at the point and elbows is an equivalence. -/
theorem isEquivalence_evalHomomorphism :
    (Free.evalHomomorphism pointModel).IsEquivalence :=
  have : ConnectedSpace ((MooreBordism.unorientedEndComparison PUnit.{1}).obj
      ((Free.endEval pointModel).obj circle)).manifold.carrier :=
    connectedSpace_circle_pointModel
  isEquivalence_evalHomomorphism_of_bijective
    (bijective_evalCell_unit pointModel)

end Canon.Bord2.Unoriented
