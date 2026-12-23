import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence.Composite
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationRestriction
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.OrientedModel
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedDuality

/-!
# From the oriented presentation to evaluation at the positive point

Evaluation in the model of points and elbows takes the generating positive point to the positive
point. So if restriction along it is an equivalence of bicategories of homomorphisms, an
equivalence by evaluation at the generator gives one by evaluation at the positive point.

## Main results

* `Bord2.Oriented.exists_evaluation_point`.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bord2.Oriented

open SymmetricMonoidalBicategoryData SymmetricMonoidalPresentation.Free

universe w v u

variable {C : Type u} [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]

/-- An equivalence by evaluation at the generating positive point gives one by evaluation at the
positive point, when restriction along the model of points and elbows is an equivalence. -/
theorem exists_evaluation_point (hR : IsBiequivalence (restrictionPseudofunctor pointModel C))
    (hF : ∃ (d : SerreData universalData.plus) (t : serreAutomorphism d ≅ 𝟙 universalData.plus)
      (F : SymmetricMonoidalHomomorphism presentation.Free C ⥤ᵖ CalabiYauObject C),
      IsEvaluationAt t F ∧ IsBiequivalence F) :
    ∃ (d : SerreData (BordismPoints.point (1 : ℤˣ)))
      (t : serreAutomorphism d ≅ 𝟙 (BordismPoints.point (1 : ℤˣ)))
      (F : SymmetricMonoidalHomomorphism (BordismPoints ℤˣ) C ⥤ᵖ CalabiYauObject C),
      IsEvaluationAt t F ∧ IsBiequivalence F := by
  obtain ⟨d, t, F, hF, hF'⟩ := hF
  exact ⟨evalSerreData pointModel d, evalTrivialisation pointModel t, _,
    isEvaluationAt_restriction pointModel hF, hR.comp hF'⟩

end Canon.Bord2.Oriented

end
