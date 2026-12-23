import Canon.Other.Proofs.Lemmas.Category.Bicategory.TwistedAdjunction
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.CircleAlgebra
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.MirroredSaddles
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Orientation.PairLoops

/-!
# The involution of the circle preserves its algebra and coalgebra

As the symmetry cells preserve the cap, the joining saddle is unchanged by turning both of its
pairs. By the cusp flips the separating saddle is conjugate to itself turned, and, its ends having
no loops of pastings, is unchanged as well. So the involution is a morphism of monoids and of
comonoids.

## Main results

* `Bord2.Unoriented.turned_saddle_eq`: the separating saddle turned is the separating saddle.
* `Bord2.Unoriented.isMonHom_circleTwist`, `Bord2.Unoriented.isComonHom_circleTwist`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

/-- The involution of the circle twists its two legs. -/
theorem circleTwist_eq_loopTwist :
    circleTwist = (BicatTwist.loopTwist evTurn coevTurn.symm).hom :=
  rfl

/-- The symmetry cells are pastings. -/
theorem isPastingIso_turns : IsPastingIso twists evTurn ∧ IsPastingIso twists coevTurn :=
  ⟨⟨.of .evTwist, .of .evUntwist⟩, ⟨.of .coevTwist, .of .coevUntwist⟩⟩

/-- Two symmetry cells of the evaluation are the syllepsis. -/
theorem evTurn_evTurn : evTurn.hom ≫ pairTurn ◁ evTurn.hom =
    (λ_ evHom).inv ≫ (syllepsis point point).hom ▷ evHom ≫ (α_ _ _ _).hom :=
  presented_eq .evTwistTwice

/-- The cap does not see the symmetry cells. -/
theorem coevTurn_cap : coevTurn.symm.hom ▷ evHom ≫ genCell .cap =
    (α_ coevHom pairTurn evHom).hom ≫ coevHom ◁ evTurn.inv ≫ genCell .cap := by
  have h : coevHom ◁ evTurn.inv ≫ genCell .cap = (α_ coevHom pairTurn evHom).inv ≫
      coevTurn.symm.hom ▷ evHom ≫ genCell .cap := presented_eq .symmetryCap
  exact ((congrArg ((α_ coevHom pairTurn evHom).hom ≫ ·) h).trans (Iso.hom_inv_id_assoc _ _)).symm

/-- The joining saddle is conjugate to itself turned. -/
theorem isConjugate_turned_saddle' :
    IsConjugate twists (pairTurn ◁ (presentedCells.saddle.inv ▷ pairTurn))
      presentedCells.saddle.inv := by
  let κ : 𝟙 pair ⟶ evHom ≫ coevHom := presentedCells.saddle.inv
  have h : κ ≫ evHom ◁ coevTurn.symm.inv = ((syllepsis point point).hom ≫ pairTurn ◁
      (λ_ pairTurn).inv) ≫ pairTurn ◁ (κ ▷ pairTurn) ≫
      (pairTurn ◁ (α_ evHom coevHom pairTurn).hom ≫ (α_ pairTurn evHom _).inv ≫
        evTurn.inv ▷ (coevHom ≫ pairTurn)) :=
    (BicatTwist.unit_invariant evTurn_evTurn presentedEvAdjunction.left_triangle
      presentedEvAdjunction.right_triangle coevTurn_cap).trans (BicatTwist.twisted_unit_eq κ).symm
  have hl := (isPastingIso_cohIso (P := presentation) (p := twists) (a := pair) (b := pair)
    (f := 𝟙 pair) (g := pairTurn ≫ pairTurn) (.syllepsis _ _)).hom.comp
      ((isPastingIso_cohIso (.idComp pairTurn)).inv.whiskerLeft pairTurn)
  have hr := ((isPastingIso_cohIso (p := twists)
    (.compAssoc evHom coevHom pairTurn)).inv.whiskerLeft pairTurn).comp
      ((isPastingIso_cohIso (.compAssoc pairTurn evHom (coevHom ≫ pairTurn))).hom.comp
        (isPastingIso_turns.1.inv.whiskerRight (coevHom ≫ pairTurn)))
  exact (isConjugate_comp_pasting hr _).symm.trans ((isConjugate_pasting_comp hl _).symm.trans
    ((IsConjugate.of_eq h.symm).trans
      (isConjugate_comp_pasting (isPastingIso_turns.2.hom.whiskerLeft evHom) _)))

section

/-- The separating saddle turned on both sides is the separating saddle. -/
theorem turned_saddle_eq :
    evHom ◁ coevTurn.symm.hom ≫ presentedCells.saddle.hom =
      (evTurn.hom ▷ (coevHom ≫ pairTurn) ≫ (α_ pairTurn evHom (coevHom ≫ pairTurn)).hom ≫
        pairTurn ◁ (α_ evHom coevHom pairTurn).inv) ≫
        pairTurn ◁ (presentedCells.saddle.hom ▷ pairTurn) ≫
          (pairTurn ◁ (λ_ pairTurn).hom ≫ (syllepsis point point).inv) := by
  obtain ⟨h₁, h₂⟩ := hasNoLoops_saddleEnds
  refine HasNoLoops.eq_of_isConjugate
    (h₂.of_iso (isPastingIso_turns.2.symm.whiskerLeft evHom)) h₁ ?_
  have hl := (isPastingIso_turns.1.hom.whiskerRight (coevHom ≫ pairTurn)).comp
    ((isPastingIso_cohIso (.compAssoc pairTurn evHom (coevHom ≫ pairTurn))).inv.comp
      ((isPastingIso_cohIso (.compAssoc evHom coevHom pairTurn)).hom.whiskerLeft pairTurn))
  have hr := ((isPastingIso_cohIso (p := twists) (.idComp pairTurn)).hom.whiskerLeft pairTurn).comp
    (isPastingIso_cohIso (P := presentation) (p := twists) (a := pair) (b := pair)
      (f := 𝟙 pair) (g := pairTurn ≫ pairTurn) (.syllepsis _ _)).inv
  exact (isConjugate_pasting_comp (isPastingIso_turns.2.symm.hom.whiskerLeft evHom) _).trans
    ((isConjugate_turned_saddle isConjugate_turned_saddle').symm.trans
      ((isConjugate_comp_pasting hr _).symm.trans (isConjugate_pasting_comp hl _).symm))

/-- The involution is a morphism of monoids. -/
theorem isMonHom_circleTwist :
    @IsMonHom ((unit : presentation.Free) ⟶ unit) _ _ circle circle circleMonObj circleMonObj
      circleTwist := by
  rw [circleTwist_eq_loopTwist]
  exact BicatTwist.isMonHom presentedCoevAdjunction evTurn_evTurn
    (turned_saddle_eq.trans (BicatTwist.twisted_counit_eq _))

end

/-- The involution is a morphism of comonoids. -/
theorem isComonHom_circleTwist :
    @IsComonHom ((unit : presentation.Free) ⟶ unit) _ _ circle circle circleComonObj circleComonObj
      circleTwist := by
  rw [circleTwist_eq_loopTwist]
  exact BicatTwist.isComonHom presentedEvAdjunction evTurn_evTurn coevTurn_cap
    (circleTwist_eq_loopTwist ▸ circleTwist_circleTwist)

end Canon.Bord2.Unoriented
