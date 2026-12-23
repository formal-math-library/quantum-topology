import Canon.Other.Proofs.Lemmas.Category.Monoidal.FoldClosings
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Completion.PreAdjunctions

/-!
# The two orders of the elbows

In the bicategory presented by the relations of precoherent data the elbows in each of the two
orders of their ends have the adjunctions by births and the zigzags. Two strands beside one,
unfolded, folded and closed, are two circles when the foldings agree and one otherwise.

## Main definitions

* `Bord2.Oriented.Pre.plusOrder`, `Bord2.Oriented.Pre.minusOrder`.

## Main results

* `Bord2.Oriented.Pre.hasCircles_plusOrder_left`, `hasCircles_plusOrder_right` and the same for
  the other order.
-/

namespace Canon.Bord2.Oriented.Pre

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free SymmetricMonoidalBicategory

/-- The coevaluation is left adjoint to the evaluation, with the birth as unit. -/
def coevAdj : coevHom ⊣ evHom :=
  data.coevAdjunctionOfMorse isPrecoherent_data.cupSaddle isPrecoherent_data.cupSaddleEv

/-- The turned coevaluation is left adjoint to the turned evaluation. -/
def turnedCoevAdj : coevHom ≫ braiding posPt negPt ⊣ braiding negPt posPt ≫ evHom :=
  coevAdj.comp (BicatAdjunction.braiding posPt negPt)

/-- The unit of the turned adjunction is pasted from the birth. -/
theorem good_turnedCoevAdj : IsBirthGood turnedCoevAdj.unit := by
  simp only [turnedCoevAdj, coevAdj, CellData.coevAdjunctionOfMorse, Bicategory.Adjunction.comp,
    Bicategory.Adjunction.compUnit, BicatAdjunction.braiding, bicategoricalComp,
    BicategoricalCoherence.iso, Bicategory.Equivalence.mkOfAdjointifyCounit, Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Category.assoc]
  refine IsGood.comp isBirthGood_cup ?_
  repeat' first
    | with_reducible apply IsGood.comp
    | with_reducible apply IsGood.whiskerLeft
    | with_reducible apply IsGood.whiskerRight
    | (refine IsGood.pasting ?_; repeat' constructor; done)
    | constructor

/-- The cusps of the positive point as an isomorphism. -/
@[simps]
def plusIso : zigzagFst evHom (coevHom ≫ braiding posPt negPt) ≅ 𝟙 posPt where
  hom := genCell .cuspPlusDeath
  inv := genCell .cuspPlusBirth
  hom_inv_id := isPrecoherent_data.cuspPlus_hom_inv
  inv_hom_id := isPrecoherent_data.cuspPlus_inv_hom

/-- The cusps of the negative point as an isomorphism. -/
@[simps]
def minusIso : zigzagSnd evHom (coevHom ≫ braiding posPt negPt) ≅ 𝟙 negPt where
  hom := genCell .cuspMinusDeath
  inv := genCell .cuspMinusBirth
  hom_inv_id := isPrecoherent_data.cuspMinus_hom_inv
  inv_hom_id := isPrecoherent_data.cuspMinus_inv_hom

/-- The elbows with the positive point first. -/
def plusOrder : Ordered posPt negPt where
  e := evHom
  c := coevHom
  e' := braiding negPt posPt ≫ evHom
  c' := coevHom ≫ braiding posPt negPt
  adj := coevAdj
  adj' := turnedCoevAdj
  good := isBirthGood_cup
  good' := good_turnedCoevAdj
  zigzag := zigzagSndCongr (Iso.refl _) (coevBraidTwice coevHom) ≪≫
    zigzagFlip evHom (coevHom ≫ braiding posPt negPt) ≪≫ plusIso
  zigzag' := (zigzagFlip (braiding negPt posPt ≫ evHom) coevHom).symm ≪≫
    zigzagSndCongr (evBraidTwice evHom).symm (Iso.refl _) ≪≫ minusIso

/-- The elbows with the negative point first. -/
def minusOrder : Ordered negPt posPt where
  e := braiding negPt posPt ≫ evHom
  c := coevHom ≫ braiding posPt negPt
  e' := evHom
  c' := coevHom
  adj := turnedCoevAdj
  adj' := coevAdj
  good := good_turnedCoevAdj
  good' := isBirthGood_cup
  zigzag := minusIso
  zigzag' := plusIso

/-- A closed sentence with the class of a power of the circle has that many circles. -/
theorem hasCircles_of_classOf {z : (unit : presentation.Free) ⟶ unit} {n : ℕ}
    (h : classOf Oriented.cusps z = End.of (coevClass ≫ evClass) ^ n) :
    HasCircles (read z) n := by
  obtain ⟨i, hi⟩ := exists_iso_of_classOf (f := z)
    (g := endoPow (Oriented.coevHom ≫ Oriented.evHom) n) (h.trans (classOf_endoPow n).symm)
  have e : ∀ n, read (endoPow (Oriented.coevHom ≫ Oriented.evHom) n) = endoPow circle n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (Sentence.comp · (.comp coevSentence evSentence)) ih
  refine ⟨i ≪≫ eqToIso (e n), hi.trans ?_⟩
  generalize e n = e'
  revert e'
  generalize endoPow circle n = z'
  rintro rfl
  exact .refl _

/-- The two circles of equal foldings. -/
theorem classOf_two :
    (coevClass ≫ evClass) ≫ coevClass ≫ evClass = End.of (coevClass ≫ evClass) ^ 2 := by
  rw [pow_two, End.mul_def]

/-- One circle. -/
theorem classOf_one : End.of (coevClass ≫ evClass) = End.of (coevClass ≫ evClass) ^ 1 :=
  (pow_one _).symm

/-- Equal left foldings with the positive point first close to two circles, different ones to
one. -/
theorem hasCircles_plusOrder_left :
    HasCircles ((plusOrder.c' ≫ tensorHom (𝟙 negPt) plusOrder.unfoldLeft) ≫
        plusOrder.closedFold (ElbowCells.foldLeft plusOrder.e)) 2 ∧
      HasCircles ((plusOrder.c' ≫ tensorHom (𝟙 negPt) plusOrder.unfoldLeft) ≫
        plusOrder.closedFold (ElbowCells.foldRight plusOrder.e')) 1 :=
  ⟨hasCircles_of_classOf ((MonoidalElbows.close_left_left evClass coevClass).trans classOf_two),
    hasCircles_of_classOf (isZigzag_classes.close_left_right.trans classOf_one)⟩

/-- Equal right foldings with the positive point first close to two circles, different ones to
one. -/
theorem hasCircles_plusOrder_right :
    HasCircles ((plusOrder.c' ≫ tensorHom (𝟙 negPt) plusOrder.unfoldRight) ≫
        plusOrder.closedFold (ElbowCells.foldRight plusOrder.e')) 2 ∧
      HasCircles ((plusOrder.c' ≫ tensorHom (𝟙 negPt) plusOrder.unfoldRight) ≫
        plusOrder.closedFold (ElbowCells.foldLeft plusOrder.e)) 1 :=
  ⟨hasCircles_of_classOf ((MonoidalElbows.close_right_right evClass coevClass).trans classOf_two),
    hasCircles_of_classOf (isZigzag_classes.close_right_left.trans classOf_one)⟩

open MonoidalCategory in
/-- The classes of the elbows turned twice. -/
theorem classes_turn_turn :
    (coevClass ≫ (β_ (letters .plus) (letters .minus)).hom) ≫
        (β_ (letters .minus) (letters .plus)).hom = coevClass ∧
      (β_ (letters .plus) (letters .minus)).hom ≫
        (β_ (letters .minus) (letters .plus)).hom ≫ evClass = evClass ∧
      (coevClass ≫ (β_ (letters .plus) (letters .minus)).hom) ≫
        (β_ (letters .minus) (letters .plus)).hom ≫ evClass = coevClass ≫ evClass :=
  ⟨by simp, by simp, by simp⟩

/-- Equal left foldings with the negative point first close to two circles, different ones to
one. -/
theorem hasCircles_minusOrder_left :
    HasCircles ((minusOrder.c' ≫ tensorHom (𝟙 posPt) minusOrder.unfoldLeft) ≫
        minusOrder.closedFold (ElbowCells.foldLeft minusOrder.e)) 2 ∧
      HasCircles ((minusOrder.c' ≫ tensorHom (𝟙 posPt) minusOrder.unfoldLeft) ≫
        minusOrder.closedFold (ElbowCells.foldRight minusOrder.e')) 1 := by
  obtain ⟨e₁, e₂, e₃⟩ := classes_turn_turn
  constructor
  · refine hasCircles_of_classOf (Eq.trans ?_ classOf_two)
    have h := MonoidalElbows.close_left_left
      ((β_ (letters .minus) (letters .plus)).hom ≫ evClass)
      (coevClass ≫ (β_ (letters .plus) (letters .minus)).hom)
    rw [e₁, e₂, e₃] at h
    exact h
  · refine hasCircles_of_classOf (Eq.trans ?_ classOf_one)
    have h := isZigzag_classes.turn.close_left_right
    rw [e₁, e₂, e₃] at h
    exact h

/-- Equal right foldings with the negative point first close to two circles, different ones to
one. -/
theorem hasCircles_minusOrder_right :
    HasCircles ((minusOrder.c' ≫ tensorHom (𝟙 posPt) minusOrder.unfoldRight) ≫
        minusOrder.closedFold (ElbowCells.foldRight minusOrder.e')) 2 ∧
      HasCircles ((minusOrder.c' ≫ tensorHom (𝟙 posPt) minusOrder.unfoldRight) ≫
        minusOrder.closedFold (ElbowCells.foldLeft minusOrder.e)) 1 := by
  obtain ⟨e₁, e₂, e₃⟩ := classes_turn_turn
  constructor
  · refine hasCircles_of_classOf (Eq.trans ?_ classOf_two)
    have h := MonoidalElbows.close_right_right
      ((β_ (letters .minus) (letters .plus)).hom ≫ evClass)
      (coevClass ≫ (β_ (letters .plus) (letters .minus)).hom)
    rw [e₁, e₂, e₃] at h
    exact h
  · refine hasCircles_of_classOf (Eq.trans ?_ classOf_one)
    have h := isZigzag_classes.turn.close_right_left
    rw [e₁, e₂, e₃] at h
    exact h

end Canon.Bord2.Oriented.Pre
