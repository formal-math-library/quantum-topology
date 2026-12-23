import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Restriction.Biequivalence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.Completions
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedEquivalence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PointAutomorphism
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PointEvaluation

/-!
# The cobordism hypothesis in dimension two, from coherence of cusps

Evaluation at the generating positive point of the oriented presentation is an equivalence onto
the Calabi–Yau objects, and evaluation in the bordism model of the presentation is an equivalence.
So evaluation at the positive point of the bordism bicategory is an equivalence.

## Main results

* `Bord2.Oriented.exists_evaluation_free`: the statement for the presented bicategory.
* `Bord2.Oriented.exists_evaluation_bordism`: the statement for bordisms.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bord2.Oriented

open SymmetricMonoidalBicategoryData SymmetricMonoidalPresentation.Free

universe w v u

variable (C : Type u) [Bicategory.{w, v} C] [SymmetricMonoidalBicategory C]

/-- Given coherence, evaluation at the generating positive point is an equivalence onto the
Calabi–Yau objects. -/
theorem exists_evaluation_free (hpre : Pre.CuspCoherence) :
    ∃ (d : SerreData universalData.plus) (t : serreAutomorphism d ≅ 𝟙 universalData.plus)
      (F : SymmetricMonoidalHomomorphism presentation.Free C ⥤ᵖ CalabiYauObject C),
      IsEvaluationAt t F ∧ IsBiequivalence F :=
  ⟨plusSerreData, plusTrivialisation, evaluation C,
    IsEvaluationAt.isEvaluationAt_evaluation C isFullyDualizableObject_plus plusTrivialisation,
    ⟨fun Y => (exists_evaluation_obj_eq (hasCompletions hpre) Y).elim fun Z hZ =>
      ⟨Z, hZ.symm ▸ ⟨𝟙 Y, 𝟙 Y, ⟨(ρ_ _).symm⟩, ⟨ρ_ _⟩⟩⟩,
    isEquivalence_mapFunctor_evaluation⟩⟩

/-- Given coherence, evaluation at the positive point of oriented bordisms, with its one
trivialisation of the Serre automorphism, is an equivalence onto the Calabi–Yau objects. -/
theorem exists_evaluation_bordism (hcoh : CuspCoherence) (hpre : Pre.CuspCoherence) :
    ∃ (d : SerreData (BordismPoints.point (1 : ℤˣ)))
      (t : serreAutomorphism d ≅ 𝟙 (BordismPoints.point (1 : ℤˣ))),
      (∀ t', t' = t) ∧
        ∃ F : SymmetricMonoidalHomomorphism (BordismPoints ℤˣ) C ⥤ᵖ CalabiYauObject C,
          IsEvaluationAt t F ∧ IsBiequivalence F := by
  obtain ⟨d, t, F, hF, hF'⟩ := exists_evaluation_point
    (isBiequivalence_restrictionPseudofunctor (I := pointModel) C
      (isEquivalence_evalHomomorphism hcoh))
    (exists_evaluation_free C hpre)
  exact ⟨d, t, fun t' => (BordismPoints.subsingleton_iso_id _).elim t' t, F, hF, hF'⟩

end Canon.Bord2.Oriented
