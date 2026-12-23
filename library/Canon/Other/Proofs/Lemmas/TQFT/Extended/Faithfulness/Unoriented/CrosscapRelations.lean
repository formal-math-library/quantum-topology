import Canon.Other.Proofs.Lemmas.Category.Bicategory.TwistedBand
import Canon.Other.Proofs.Lemmas.Category.Frobenius.CrosscapBand
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.SaddleSlide

/-!
# The relations of the crosscap in the unoriented presentation

The band on the coevaluation gives an endomorphism of the circle. By the two slides of saddles the
involution is absorbed beside it and two of them are a copy, involution and product, so at the
birth of a circle it is a crosscap. It is the crosscap of the presentation, as pastings between
circles are the identity or the involution.

## Main results

* `Bord2.Unoriented.isCrosscap_circleTwist`: the involution and the crosscap satisfy the relations.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

attribute [local instance] circleMonObj circleComonObj

/-- The band on the circle. -/
noncomputable abbrev circleBand : circle ⟶ circle := mobiusCoev ▷ evHom

/-- The band commutes with the multiplication of the circle on the left. -/
theorem mul_circleBand :
    (@MonObj.mul ((unit : presentation.Free) ⟶ unit) _ _ circle circleMonObj) ≫ circleBand =
      circleBand ▷ circle ≫
        @MonObj.mul ((unit : presentation.Free) ⟶ unit) _ _ circle circleMonObj :=
  BicatTwist.band_mul saddleCell mobiusCoev

section Relations

/-- The band at the birth of a circle is a crosscap, absorbing the involution. -/
theorem circleBand_relations :
    circleTwist ≫ circleBand = circleBand ∧ circleBand ≫ circleTwist = circleBand ∧
      FrobeniusWord.IsCrosscap (C := (unit : presentation.Free) ⟶ unit) (A := circle) circleTwist
        (genCell .cup ≫ circleBand) := by
  have := isMonHom_circleTwist
  have := isComonHom_circleTwist
  have : IsCommMonObj circle := isCommMonObj_circle
  have hband := BicatTwist.band_twist (U := coevTurn.symm) saddleCell saddleCell' mobiusCoev
    band_annulus_turn
  have hsq := ((comp_whiskerRight mobiusCoev mobiusCoev evHom).symm.trans
    (congrArg (· ▷ evHom) turned_annulus_eq.symm)).trans
      (BicatTwist.band_square (U := coevTurn.symm) evTurn_evTurn
        (turned_saddle_eq.trans (BicatTwist.twisted_counit_eq _)) saddleCell')
  have h := FrobeniusWord.band_absorb (C := (unit : presentation.Free) ⟶ unit) (A := circle)
    (φ := circleTwist) (Λ := circleBand) mul_circleBand hband
  exact ⟨h.1, h.2, FrobeniusWord.isCrosscap_of_band (C := (unit : presentation.Free) ⟶ unit)
    (A := circle) (φ := circleTwist) (Λ := circleBand) mul_circleBand hband
      circleTwist_circleTwist hsq⟩

/-- A pasting between circles is the identity or the involution. -/
theorem eq_id_or_circleTwist {θ : circle ⟶ circle} (hθ : IsPastingOf twists θ) :
    θ = 𝟙 circle ∨ θ = circleTwist := by
  obtain ⟨_, σ, τ, hσ, hτ, e⟩ := exists_isShuffle_twists (n := 1) (k := 1)
    (((isPastingIso_cohIso (.idComp circle)).hom.comp hθ).comp
      (isPastingIso_cohIso (.idComp circle)).inv)
  rw [isShuffle_eq_refl hσ le_rfl, Iso.refl_hom, Category.id_comp, eqToHom_refl,
    Category.comp_id] at e
  have e' : θ = (λ_ circle).inv ≫ τ ≫ (λ_ circle).hom :=
    (eq_conj_self (λ_ circle) θ).trans
      (congrArg (fun x => (λ_ circle).inv ≫ x ≫ (λ_ circle).hom) e)
  cases hτ with
  | keep h =>
    cases h
    exact .inl (e'.trans ((congrArg (fun x => (λ_ circle).inv ≫ x ≫ _) (id_whiskerRight _ _)).trans
      (by simp)))
  | twist h =>
    cases h
    exact .inr (e'.trans ((congrArg (fun x => (λ_ circle).inv ≫ x ≫ _)
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))).trans
        (leftUnitor_conj_eq circleTwist)))

/-- The turned saddle behind the coevaluation is the band. -/
theorem whiskerLeft_turnedSaddle : coevHom ◁ turnedSaddle = circleBand := by
  have hs := (exists_isPastingIso_of_cls classOf_turnedPiece_ends.1).choose_spec
  have ht := (exists_isPastingIso_of_cls classOf_turnedPiece_ends.2).choose_spec
  have h : IsConjugate twists (coevHom ◁ turnedSaddle) circleBand :=
    ((isConjugate_pasting_comp hs.inv _).trans ((isConjugate_comp_pasting ht.hom _).trans
      ((isConjugate_mobiusPoint.symm.tensor (IsConjugate.refl _)).whiskerRight _))).whiskerLeft
        coevHom |>.trans ((IsConjugate.whisker_assoc _ _ _).symm.trans
          (((isConjugate_pasting_comp isPastingIso_coevIdIso.inv _).trans
            (isConjugate_comp_pasting isPastingIso_coevIdIso.hom _)).symm.whiskerRight _))
  obtain ⟨i, j, hi, hj, e⟩ := h
  obtain ⟨hl, hr, -⟩ := circleBand_relations
  have e₁ : i.hom ≫ circleBand = circleBand := by
    rcases eq_id_or_circleTwist hi.hom with hi' | hi' <;> rw [hi']
    · exact Category.id_comp _
    · exact hl
  have e₂ : circleBand ≫ j.inv = circleBand := by
    rcases eq_id_or_circleTwist hj.inv with hj' | hj' <;> rw [hj']
    · exact Category.comp_id _
    · exact hr
  rw [← Category.comp_id (coevHom ◁ turnedSaddle), ← j.hom_inv_id, reassoc_of% e,
    reassoc_of% e₁, e₂]

/-- The involution and the crosscap satisfy the crosscap relations. -/
theorem isCrosscap_circleTwist :
    FrobeniusWord.IsCrosscap (C := (unit : presentation.Free) ⟶ unit) (A := circle) circleTwist
      crosscap := by
  rw [show crosscap = genCell .cup ≫ circleBand from
    congrArg (genCell .cup ≫ ·) whiskerLeft_turnedSaddle]
  exact circleBand_relations.2.2

end Relations

end Canon.Bord2.Unoriented
