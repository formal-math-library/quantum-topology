import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreCoherence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Coherence
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedHypothesis
import Canon.Other.Proofs.Category.Biequivalence
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Evaluation
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.SerreTrivialisation
import Canon.Other.Proofs.TQFT.Extended.Point
import Canon.Other.Proofs.TQFT.Extended.SymmetricMonoidal

/-!
# Proof of the oriented cobordism hypothesis in dimension two
-/

open CategoryTheory Bicategory

namespace Canon

-- The statement takes the category of endomorphisms of the point from the bicategory.
attribute [local instance 2000] CategoryTheory.Bicategory.homCategory

universe w v u

/-- The oriented cobordism hypothesis in dimension two.

Route: the proof by generators and relations that Hesse, Schweigert and Valentino refer to. The
oriented presentation theorem of Schommer-Pries is used as
`Bord2.Oriented.isEquivalence_evalHomomorphism`, whose coherence input is
`Bord2.Oriented.exists_isShuffle_of_isPastingOf`, and `isBiequivalence_restrictionPseudofunctor`
turns it into an equivalence of the bicategories of homomorphisms. Out of the presented bicategory,
his description of homomorphisms, transformations and modifications by values at generators gives
`Bord2.Oriented.exists_evaluation_obj_eq` and
`Bord2.Oriented.isEquivalence_mapFunctor_evaluation`. Pstrągowski's completion of dual pairs to
coherent ones is `Bord2.Oriented.hasCompletions`. The single trivialisation on the point comes from
`BordismPoints.subsingleton_iso_id`. Departures: fixed points of the circle action are not formed,
trivialisations of the Serre automorphism taking their place, and the framed hypothesis is not
used. -/
theorem orientedCobordismHypothesis_proved (C : Type u) [Bicategory.{w, v} C]
    [SymmetricMonoidalBicategory C] :
    ∃ τ : SerreTrivialisation (BordismPoints.point (1 : ℤˣ)),
      (∀ τ' : SerreTrivialisation (BordismPoints.point (1 : ℤˣ)),
        τ'.toSerreData = τ.toSerreData → τ' = τ) ∧
        ∃ F : SymmetricMonoidalHomomorphism (BordismPoints ℤˣ) C ⥤ᵖ CalabiYauObject C,
          IsEvaluationAt τ.trivialisation F ∧ IsBiequivalence F := by
  obtain ⟨d, t, ht, h⟩ := Bord2.Oriented.exists_evaluation_bordism C
    Bord2.Oriented.exists_isShuffle_of_isPastingOf Bord2.Oriented.Pre.cuspCoherence
  refine ⟨⟨d, t⟩, fun τ' e => ?_, h⟩
  obtain ⟨d', t'⟩ := τ'
  cases e
  exact congrArg _ (ht t')

end Canon
