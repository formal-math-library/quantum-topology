import Canon.Other.Proofs.Lemmas.Category.Monoidal.MirroredFolds
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Generated

/-!
# The cusp flips as a mirror of the saddles

Beside a third point, folded on either side, a 2-morphism of a pair gives two pieces. Exchanging
the outer points turns one into the other piece of the 2-morphism turned on both sides by the
braiding, and by the cusp flips each piece of either saddle is conjugate by cusps and symmetry
cells to the other piece of the opposite saddle. So if one saddle is conjugate to itself turned,
so is the other.

## Main definitions

* `Bord2.Unoriented.pairTurn`, `Bord2.Unoriented.rightPiece`, `Bord2.Unoriented.leftPiece`.

## Main results

* `Bord2.Unoriented.isConjugate_turned_saddle`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free ClassCategory

/-- The two points of a pair are exchanged. -/
abbrev pairTurn : pair ⟶ pair := braiding point point

/-- A pasting before a 2-morphism may be removed up to conjugacy. -/
theorem isConjugate_pasting_comp {a b : presentation.Free} {f g h : a ⟶ b} {θ : f ⟶ g}
    (hθ : IsPastingOf twists θ) (η : g ⟶ h) : IsConjugate twists (θ ≫ η) η := by
  obtain ⟨i, rfl, hi⟩ := exists_isPastingIso_eq hθ
  exact ⟨i, Iso.refl h, hi, .refl h, by simp⟩

/-- A pasting after a 2-morphism may be removed up to conjugacy. -/
theorem isConjugate_comp_pasting {a b : presentation.Free} {f g h : a ⟶ b} {θ : g ⟶ h}
    (hθ : IsPastingOf twists θ) (η : f ⟶ g) : IsConjugate twists (η ≫ θ) η := by
  obtain ⟨i, rfl, hi⟩ := exists_isPastingIso_eq hθ
  exact ⟨Iso.refl f, i.symm, .refl f, hi.symm, by simp⟩

/-- A 2-morphism of a pair beside a point, folded on the right. -/
abbrev rightPiece {u v : pair ⟶ pair} (η : u ⟶ v) :
    tensorHom u (𝟙 point) ≫ fold ⟶ tensorHom v (𝟙 point) ≫ fold :=
  tensorHom₂ η (𝟙 (𝟙 point)) ▷ fold

/-- A 2-morphism of a pair behind a point, folded on the left. -/
abbrev leftPiece {u v : pair ⟶ pair} (η : u ⟶ v) :=
  (SymmetricMonoidalBicategoryData.associator point point point).hom ◁
    (tensorHom₂ (𝟙 (𝟙 point)) η ▷
      ((SymmetricMonoidalBicategoryData.associator point point point).inv ≫
        ElbowCells.foldLeft (a := point) evHom))

/-- The outer two of three points are exchanged. -/
abbrev outerExchange : tensorObj pair point ⟶ tensorObj pair point :=
  ((SymmetricMonoidalBicategoryData.associator point point point).hom ≫ braiding point pair) ≫
    tensorHom pairTurn (𝟙 point)

/-- Exchanging the outer points twice is the identity, up to pastings. -/
theorem classOf_outerExchange_twice :
    classOf twists (outerExchange ≫ outerExchange) =
      classOf twists (𝟙 (tensorObj pair point)) :=
  MonoidalElbows.mirror_mirror (C := ClassCategory TwistFree) letter

/-- The left fold behind a rotation is the right fold behind an exchange, up to pastings. -/
theorem classOf_mirrored_fold :
    classOf twists (braiding pair point ≫
        (SymmetricMonoidalBicategoryData.associator point point point).inv ≫
          ElbowCells.foldLeft (a := point) evHom) =
      classOf twists (tensorHom pairTurn (𝟙 point) ≫ fold) :=
  MonoidalElbows.mirrored_fold (C := ClassCategory TwistFree) turn_classes.1

/-- Pieces of conjugates are conjugate. -/
theorem isConjugate_rightPiece {u v u' v' : pair ⟶ pair} {η : u ⟶ v} {η' : u' ⟶ v'}
    (h : IsConjugate twists η η') :
    IsConjugate twists (rightPiece η) (rightPiece η') :=
  (h.tensor (IsConjugate.refl _)).whiskerRight _

/-- A 2-morphism is conjugate to itself turned twice on the left. -/
theorem isConjugate_turn_turn {u v : pair ⟶ pair} (η : u ⟶ v) :
    IsConjugate twists η (pairTurn ◁ (pairTurn ◁ η)) :=
  (IsConjugate.id_whiskerLeft η).symm.trans
    ((IsConjugate.congr_whiskerLeft (isPastingIso_cohIso (P := presentation) (a := pair) (b := pair)
      (f := 𝟙 pair) (g := pairTurn ≫ pairTurn) (.syllepsis _ _)) η).trans
      (IsConjugate.comp_whiskerLeft _ _ _))

/-- Exchanging the outer points turns a left piece into a right piece of the turned 2-morphism. -/
theorem isConjugate_leftPiece {u v : pair ⟶ pair} (η : u ⟶ v) :
    IsConjugate twists (leftPiece η)
      (outerExchange ◁ rightPiece (pairTurn ◁ (η ▷ pairTurn))) := by
  let α := SymmetricMonoidalBicategoryData.associator point point point
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_mirrored_fold
  have h₁ : IsConjugate twists (leftPiece η)
      ((α.hom ≫ braiding point pair) ◁ rightPiece (η ▷ pairTurn)) :=
    ((((IsConjugate.id_tensor (𝟙 point) η).whiskerRight _).trans
      ((IsConjugate.whiskerRight_comp _ _ _).trans
        ((IsConjugate.whisker_assoc _ _ _).trans
          (((IsConjugate.congr_whiskerRight _ hi).trans
            ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
              ((IsConjugate.tensor_whiskerRight η _ point).symm.whiskerRight _))).whiskerLeft
            _)))).whiskerLeft _).trans (IsConjugate.comp_whiskerLeft _ _ _).symm
  have h₂ : ∀ {x y : pair ⟶ pair} (θ : x ⟶ y),
      IsConjugate twists (rightPiece (pairTurn ◁ θ))
        (tensorHom pairTurn (𝟙 point) ◁ rightPiece θ) :=
    fun θ => ((IsConjugate.tensor_whiskerLeft _ θ point).whiskerRight _).trans
      (IsConjugate.whisker_assoc _ _ _)
  exact h₁.trans ((((isConjugate_rightPiece (isConjugate_turn_turn (η ▷ pairTurn))).trans
    (h₂ _)).whiskerLeft _).trans (IsConjugate.comp_whiskerLeft _ _ _).symm)

/-- By the cusp flip the right piece of the separating saddle is the left piece of the joining
one. -/
theorem isConjugate_flip :
    IsConjugate twists (rightPiece presentedCells.saddle.hom)
      (leftPiece presentedCells.saddle.inv) := by
  have h : IsConjugate twists presentedCells.flipCuspSaddle presentedCells.flipSaddleCusp :=
    .of_eq presentedCells_flip
  simp only [ElbowCells.flipCuspSaddle, ElbowCells.flipSaddleCusp, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIso_hom, tensorIso_inv,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at h
  iterate 11 replace h := (isConjugate_pasting_comp (by
    repeat' first | with_reducible exact isPastingOf_cusps.2.2 | constructor) _).symm.trans h
  replace h := (isConjugate_comp_pasting (by repeat' constructor) _).symm.trans h
  iterate 6 replace h := h.trans (isConjugate_pasting_comp (by repeat' constructor) _)
  exact h.trans (isConjugate_comp_pasting (by
    repeat' first | with_reducible exact isPastingOf_cusps.1.1 | constructor) _)

/-- By the reversed cusp flip the left piece of the separating saddle is the right piece of the
joining one. -/
theorem isConjugate_flipRev :
    IsConjugate twists (leftPiece presentedCells.saddle.hom)
      (rightPiece presentedCells.saddle.inv) := by
  have h : IsConjugate twists presentedCells.flipCuspSaddleRev presentedCells.flipSaddleCuspRev :=
    .of_eq presentedCells_flipRev
  simp only [ElbowCells.flipCuspSaddleRev, ElbowCells.flipSaddleCuspRev, bicategoricalComp,
    BicategoricalCoherence.iso, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, whiskerLeftIso_hom, whiskerRightIso_hom, tensorIso_hom, tensorIso_inv,
    comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc] at h
  iterate 14 replace h := (isConjugate_pasting_comp (by
    repeat' first | with_reducible exact isPastingOf_cusps.1.2 | constructor) _).symm.trans h
  replace h := (isConjugate_comp_pasting (by repeat' constructor) _).symm.trans h
  iterate 2 replace h := h.trans (isConjugate_pasting_comp (by repeat' constructor) _)
  exact h.trans (isConjugate_comp_pasting (by
    repeat' first | with_reducible exact isPastingOf_cusps.2.1 | constructor) _)

/-- If the joining saddle is conjugate to itself turned, so is the separating one. -/
theorem isConjugate_turned_saddle
    (h' : IsConjugate twists (pairTurn ◁ (presentedCells.saddle.inv ▷ pairTurn))
      presentedCells.saddle.inv) :
    IsConjugate twists (pairTurn ◁ (presentedCells.saddle.hom ▷ pairTurn))
      presentedCells.saddle.hom := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_outerExchange_twice
  have hω : ∀ {x y : tensorObj pair point ⟶ point} (θ : x ⟶ y),
      IsConjugate twists θ (outerExchange ◁ (outerExchange ◁ θ)) := fun θ =>
    (IsConjugate.id_whiskerLeft θ).symm.trans
      ((IsConjugate.congr_whiskerLeft hi.symm θ).trans (IsConjugate.comp_whiskerLeft _ _ _))
  have a₁ := (isConjugate_leftPiece _).symm.trans
    (isConjugate_flipRev.trans (isConjugate_rightPiece h'.symm))
  have a₂ := (isConjugate_leftPiece _).symm.trans isConjugate_flip.symm
  have a : IsConjugate twists (rightPiece (pairTurn ◁ (presentedCells.saddle.hom ▷ pairTurn)))
      (rightPiece presentedCells.saddle.hom) :=
    (hω _).trans ((a₁.whiskerLeft _).trans a₂)
  exact (isConjugate_bend _).trans
    ((((a.tensor (IsConjugate.refl _)).whiskerLeft _).whiskerLeft _).trans
      (isConjugate_bend _).symm)

end Canon.Bord2.Unoriented
