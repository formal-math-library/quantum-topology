import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.ThreeStrands

/-!
# Sliding one saddle past another

Saddles in two slots of three points commute by interchange. So a saddle after a saddle is a
crosscap band on the point beside a saddle, in two ways: a band beside the annulus of two saddles
is unchanged by turning the first two points, and two saddles with a turn between, closed in
front, are two bands.

## Main definitions

* `Bord2.Unoriented.mobiusPoint`, `Bord2.Unoriented.mobiusCoev`: the turned saddle as a band on
  the point and on the coevaluation.

## Main results

* `Bord2.Unoriented.band_annulus_turn`, `Bord2.Unoriented.turned_annulus_eq`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
  ClassCategory

/-- The first end of the folded saddle, with the two elbows. -/
abbrev pieceSource : tensorObj pair point ⟶ point :=
  tensorHom (evHom ≫ coevHom) (𝟙 point) ≫ fold

/-- The second end of the folded saddle, with the pair. -/
abbrev pieceTarget : tensorObj pair point ⟶ point := tensorHom (𝟙 pair) (𝟙 point) ≫ fold

/-- Classes of composites do not depend on their bracketing. -/
theorem classOf_assoc {a b c d : presentation.Free} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    classOf twists ((f ≫ g) ≫ h) = classOf twists (f ≫ g ≫ h) :=
  show (classOf twists f ≫ classOf twists g) ≫ classOf twists h =
    classOf twists f ≫ classOf twists g ≫ classOf twists h from Category.assoc _ _ _

/-- Equal classes behind a 1-morphism give equal classes. -/
theorem classOf_comp_left {a b c : presentation.Free} (f : a ⟶ b) {g g' : b ⟶ c}
    (h : classOf twists g = classOf twists g') :
    classOf twists (f ≫ g) = classOf twists (f ≫ g') :=
  show classOf twists f ≫ classOf twists g = classOf twists f ≫ classOf twists g' by rw [h]

/-- Equal classes in front of a 1-morphism give equal classes. -/
theorem classOf_comp_right {a b c : presentation.Free} {f f' : a ⟶ b}
    (h : classOf twists f = classOf twists f') (g : b ⟶ c) :
    classOf twists (f ≫ g) = classOf twists (f' ≫ g) :=
  show classOf twists f ≫ classOf twists g = classOf twists f' ≫ classOf twists g by rw [h]

/-- The identity disappears from classes. -/
theorem classOf_id_comp {a b : presentation.Free} (g : a ⟶ b) :
    classOf twists (𝟙 a ≫ g) = classOf twists g :=
  show classOf twists (𝟙 a) ≫ classOf twists g = classOf twists g from Category.id_comp _

/-- The ends of the turned piece are the point, up to pastings. -/
theorem classOf_turnedPiece_point :
    classOf twists (insertPair ≫
      tensorHom ((evHom ≫ coevHom) ≫ braiding point point) (𝟙 point) ≫ fold) =
        classOf twists (𝟙 point) ∧
    classOf twists (insertPair ≫
      tensorHom (𝟙 pair ≫ braiding point point) (𝟙 point) ≫ fold) = classOf twists (𝟙 point) :=
  ⟨isZigzag_classes.insert_elbows_fold turn_classes.2,
    isZigzag_classes.insert_turn_fold turn_classes.1 turn_classes.2⟩

/-- The coevaluation before two points left alone is the coevaluation. -/
abbrev coevIdIso : coevHom ≫ tensorHom (𝟙 point) (𝟙 point) ≅ coevHom :=
  whiskerLeftIso coevHom (tensorId point point) ≪≫ ρ_ coevHom

/-- The coherence of two points left alone is a pasting. -/
theorem isPastingIso_coevIdIso : IsPastingIso twists coevIdIso :=
  ((isPastingIso_cohIso (.tensorId point.word point.word)).symm.whiskerLeft coevHom).trans
    (isPastingIso_cohIso (.compId coevHom))

/-- The turned saddle as a band on the point. -/
noncomputable def mobiusPoint : 𝟙 point ⟶ 𝟙 point :=
  (exists_isPastingIso_of_cls classOf_turnedPiece_point.1).choose.inv ≫ turnedPiece ≫
    (exists_isPastingIso_of_cls classOf_turnedPiece_point.2).choose.hom

/-- The turned saddle as a band on the coevaluation. -/
noncomputable def mobiusCoev : coevHom ⟶ coevHom :=
  coevIdIso.inv ≫ coevHom ◁ tensorHom₂ mobiusPoint (𝟙 (𝟙 point)) ≫ coevIdIso.hom

/-- The band on the point is the turned piece. -/
theorem isConjugate_mobiusPoint : IsConjugate twists mobiusPoint turnedPiece := by
  have hs := (exists_isPastingIso_of_cls classOf_turnedPiece_point.1).choose_spec
  have ht := (exists_isPastingIso_of_cls classOf_turnedPiece_point.2).choose_spec
  exact (isConjugate_pasting_comp hs.inv _).trans (isConjugate_comp_pasting ht.hom _)

/-- The band on the point is either saddle behind an inserted and turned pair. -/
theorem isConjugate_mobiusPoint_saddles :
    IsConjugate twists mobiusPoint ((insertPair ≫ turnFirst) ◁ rightPiece saddleCell) ∧
      IsConjugate twists mobiusPoint ((insertPair ≫ turnFirst) ◁ rightPiece saddleCell') := by
  have h : IsConjugate twists mobiusPoint ((insertPair ≫ turnFirst) ◁ rightPiece saddleCell) :=
    isConjugate_mobiusPoint.trans
      (((((IsConjugate.tensor_whiskerRight saddleCell pairTurn point).whiskerRight fold).trans
        ((IsConjugate.whiskerRight_comp _ _ _).trans
          (isConjugate_slot_turn isConjugate_turned_saddles.1))).whiskerLeft insertPair).trans
        (IsConjugate.comp_whiskerLeft _ _ _).symm)
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := twists)
    (f := (insertPair ≫ turnFirst) ≫ outerExchange) (g := insertPair ≫ turnFirst)
    ((classOf_assoc _ _ _).trans classOf_insertPair_turn_outerExchange)
  exact ⟨h, h.trans ((isConjugate_rightPiece_exchange.1.whiskerLeft _).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans (IsConjugate.congr_whiskerLeft hi _)))⟩

/-- Turning the first two points keeps the elbows beside a point, up to pastings. -/
theorem classOf_turnFirst_source :
    classOf twists (turnFirst ≫ pieceSource) = classOf twists pieceSource := by
  refine (classOf_assoc _ _ _).symm.trans (classOf_comp_right ?_ fold)
  change MonoidalCategoryStruct.whiskerRight (BraidedCategory.braiding letter letter).hom letter ≫
      MonoidalCategoryStruct.whiskerRight (evClass ≫ coevClass) letter =
    MonoidalCategoryStruct.whiskerRight (evClass ≫ coevClass) letter
  exact (MonoidalCategory.comp_whiskerRight _ _ _).symm.trans
    (congrArg (MonoidalCategoryStruct.whiskerRight · letter)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ coevClass) turn_classes.1)))

/-- The second end of the folded saddle is the fold, up to pastings. -/
theorem classOf_pieceTarget : classOf twists pieceTarget = classOf twists fold := by
  change MonoidalCategoryStruct.whiskerRight (𝟙 (MonoidalCategoryStruct.tensorObj letter letter))
      letter ≫ classOf twists fold = classOf twists fold
  rw [MonoidalCategory.id_whiskerRight]
  exact Category.id_comp _

/-- The exchange of two slots takes the pairings to pairings, up to pastings. -/
theorem classOf_exchanged_ends :
    classOf twists ((outerExchange ≫ turnFirst) ≫ pieceSource) = classOf twists fold ∧
      classOf twists ((outerExchange ≫ turnFirst) ≫ pieceTarget) =
        classOf twists (turnFirst ≫ fold) :=
  ⟨(classOf_assoc _ _ _).trans ((classOf_comp_left _
      (classOf_turnFirst_source.trans classOf_foldLeft_turned)).trans
        classOf_outerExchange_foldLeft),
    (classOf_comp_left _ classOf_pieceTarget).trans
      ((classOf_assoc _ _ _).trans classOf_outerExchange_turned)⟩

/-- An inserted pair, exchanged and turned, is an inserted and turned pair, up to pastings. -/
theorem classOf_closeFirst_exchanged :
    classOf twists (closeFirst ≫ outerExchange ≫ turnFirst) =
      classOf twists (insertPair ≫ turnFirst) :=
  (classOf_assoc _ _ _).symm.trans (classOf_comp_right classOf_closeFirst_outerExchange _)

/-- A saddle in the exchanged slot, closed in front, is the band. -/
theorem isConjugate_closeFirst_exchanged :
    IsConjugate twists (closeFirst ◁ ((outerExchange ≫ turnFirst) ◁ rightPiece saddleCell))
        mobiusPoint ∧
      IsConjugate twists (closeFirst ◁ ((outerExchange ≫ turnFirst) ◁ rightPiece saddleCell'))
        mobiusPoint := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_closeFirst_exchanged
  constructor
  · exact (IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.congr_whiskerLeft hi _).trans isConjugate_mobiusPoint_saddles.1.symm)
  · exact (IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.congr_whiskerLeft hi _).trans isConjugate_mobiusPoint_saddles.2.symm)

/-- The band on the first pairing, as a 2-endomorphism of the first end of the folded saddle. -/
noncomputable def bandSource : pieceSource ⟶ pieceSource :=
  (ρ_ pieceSource).inv ≫ pieceSource ◁ mobiusPoint ≫ (ρ_ pieceSource).hom

/-- The band commutes with all 2-endomorphisms of the first end. -/
theorem bandSource_comm (N : pieceSource ⟶ pieceSource) : bandSource ≫ N = N ≫ bandSource := by
  rw [bandSource, Category.assoc, Category.assoc, ← rightUnitor_naturality,
    whisker_exchange_assoc, rightUnitor_inv_naturality_assoc]

/-- The band on the first end is the band after the first pairing. -/
theorem isConjugate_bandSource :
    IsConjugate twists bandSource (ElbowCells.foldLeft (a := point) evHom ◁ mobiusPoint) := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_foldLeft_turned
  exact (isConjugate_pasting_comp (isPastingIso_cohIso (.compId pieceSource)).inv _).trans
    ((isConjugate_comp_pasting (isPastingIso_cohIso (.compId pieceSource)).hom _).trans
      (IsConjugate.congr_whiskerLeft hi _))

/-- A saddle in the exchanged slot behind the elbows beside a point is the band. -/
theorem isConjugate_elbows_exchanged :
    IsConjugate twists (tensorHom (evHom ≫ coevHom) (𝟙 point) ◁
        ((outerExchange ≫ turnFirst) ◁ rightPiece saddleCell)) bandSource := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_elbows_beside
  exact (IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans
    ((isConjugate_closeFirst_exchanged.1.whiskerLeft _).trans isConjugate_bandSource.symm))

/-- A 2-morphism behind two identities side by side is itself, up to pastings. -/
theorem isConjugate_id_beside {V V' : tensorObj pair point ⟶ point} (θ : V ⟶ V') :
    IsConjugate twists (tensorHom (𝟙 pair) (𝟙 point) ◁ θ) θ :=
  (IsConjugate.congr_whiskerLeft
    (isPastingIso_cohIso (.tensorId pair.word point.word)).symm θ).trans
    (IsConjugate.id_whiskerLeft θ)

/-- Turning the first two points fixes the band. -/
theorem isConjugate_turn_bandSource : IsConjugate twists (turnFirst ◁ bandSource) bandSource := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := twists)
    (f := turnFirst ≫ ElbowCells.foldLeft (a := point) evHom)
    (g := ElbowCells.foldLeft (a := point) evHom)
    ((classOf_comp_left turnFirst classOf_foldLeft_turned.symm).trans
      (classOf_turnFirst_source.trans classOf_foldLeft_turned))
  exact (isConjugate_bandSource.whiskerLeft _).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
    ((IsConjugate.congr_whiskerLeft hi _).trans isConjugate_bandSource.symm))

/-- The band on the coevaluation, beside a point and folded, is the band on the first end. -/
theorem isConjugate_rightPiece_band :
    IsConjugate twists (rightPiece (evHom ◁ mobiusCoev)) bandSource := by
  let α := SymmetricMonoidalBicategoryData.associator point point point
  let ρ' := SymmetricMonoidalBicategoryData.rightUnitor point
  have hm : IsConjugate twists mobiusCoev (coevHom ◁ tensorHom₂ mobiusPoint (𝟙 (𝟙 point))) :=
    (isConjugate_pasting_comp isPastingIso_coevIdIso.inv _).trans
      (isConjugate_comp_pasting isPastingIso_coevIdIso.hom _)
  obtain ⟨u, hu⟩ := exists_isPastingIso_of_cls (p := twists) (f := ρ'.hom ≫ ρ'.inv)
    (g := 𝟙 point) (MonoidalCategoryStruct.rightUnitor letter).inv_hom_id
  obtain ⟨v, hv⟩ := exists_isPastingIso_of_cls (p := twists) (f := ρ'.inv ≫ ρ'.hom)
    (g := 𝟙 (tensorObj point unit)) (MonoidalCategoryStruct.rightUnitor letter).hom_inv_id
  have unit_right : IsConjugate twists (tensorHom₂ mobiusPoint (𝟙 (𝟙 unit)) ▷ ρ'.inv)
      (ρ'.inv ◁ mobiusPoint) :=
    ((((IsConjugate.id_whiskerLeft _).symm.trans
      ((IsConjugate.congr_whiskerLeft hv.symm _).trans
        ((IsConjugate.comp_whiskerLeft _ _ _).trans
          ((IsConjugate.rightUnitor_whiskerRight mobiusPoint).symm.whiskerLeft _)))).whiskerRight
        _).trans
      ((IsConjugate.whisker_assoc _ _ _).trans
        (((IsConjugate.whiskerRight_comp _ _ _).trans
          ((IsConjugate.congr_whiskerRight _ hu).trans
            (IsConjugate.whiskerRight_id _))).whiskerLeft _)))
  obtain ⟨k, hk⟩ := exists_isPastingIso_of_cls (p := twists)
    (f := α.inv ≫ fold) (g := tensorHom (𝟙 point) evHom ≫ ρ'.inv)
    ((classOf_assoc α.inv α.hom _).symm.trans ((classOf_comp_right (show
      classOf twists (α.inv ≫ α.hom) = classOf twists (𝟙 _) from
        (MonoidalCategoryStruct.associator letter letter letter).inv_hom_id) _).trans
          (classOf_id_comp _)))
  have folded : IsConjugate twists
      (tensorHom₂ (tensorHom₂ mobiusPoint (𝟙 (𝟙 point))) (𝟙 (𝟙 point)) ▷ fold)
      ((α.hom ≫ tensorHom (𝟙 point) evHom ≫ ρ'.inv) ◁ mobiusPoint) :=
    ((IsConjugate.tensor_id_id mobiusPoint point point).whiskerRight _).trans
      ((IsConjugate.whiskerRight_comp _ _ _).trans ((IsConjugate.whisker_assoc _ _ _).trans
        ((((IsConjugate.congr_whiskerRight _ hk).trans
          ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
            (((IsConjugate.tensor_id_slide mobiusPoint evHom).symm.whiskerRight _).trans
              ((IsConjugate.whisker_assoc _ _ _).trans
                ((unit_right.whiskerLeft _).trans
                  (IsConjugate.comp_whiskerLeft _ _ _).symm))))).whiskerLeft _).trans
          (IsConjugate.comp_whiskerLeft _ _ _).symm)))
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls (p := twists)
    (f := (tensorHom evHom (𝟙 point) ≫ tensorHom coevHom (𝟙 point)) ≫
      α.hom ≫ tensorHom (𝟙 point) evHom ≫ ρ'.inv) (g := pieceSource) (by
      change (MonoidalCategoryStruct.whiskerRight evClass letter ≫
          MonoidalCategoryStruct.whiskerRight coevClass letter) ≫ classOf twists fold =
        MonoidalCategoryStruct.whiskerRight (evClass ≫ coevClass) letter ≫ classOf twists fold
      rw [MonoidalCategory.comp_whiskerRight])
  refine (isConjugate_rightPiece (hm.whiskerLeft evHom)).trans ?_
  refine (((IsConjugate.comp_whiskerLeft _ _ _).symm.tensor (IsConjugate.refl _)).whiskerRight
    _).trans ?_
  refine ((IsConjugate.tensor_whiskerLeft _ _ point).whiskerRight _).trans
    ((IsConjugate.whisker_assoc _ _ _).trans ?_)
  obtain ⟨m, hm'⟩ := exists_isPastingIso_of_cls (p := twists)
    (f := tensorHom (evHom ≫ coevHom) (𝟙 point))
    (g := tensorHom evHom (𝟙 point) ≫ tensorHom coevHom (𝟙 point))
    (MonoidalCategory.comp_whiskerRight evClass coevClass letter)
  exact (IsConjugate.congr_whiskerLeft hm' _).trans ((folded.whiskerLeft _).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans ((IsConjugate.congr_whiskerLeft hj _).trans
      ((isConjugate_pasting_comp (isPastingIso_cohIso (.compId pieceSource)).inv _).trans
        (isConjugate_comp_pasting (isPastingIso_cohIso (.compId pieceSource)).hom _)).symm)))

/-- Pieces of composites are composites of pieces. -/
theorem rightPiece_comp {u v w : pair ⟶ pair} (η : u ⟶ v) (θ : v ⟶ w) :
    rightPiece (η ≫ θ) = rightPiece η ≫ rightPiece θ := by
  change tensorHom₂ (η ≫ θ) (𝟙 (𝟙 point)) ▷ fold =
    tensorHom₂ η (𝟙 (𝟙 point)) ▷ fold ≫ tensorHom₂ θ (𝟙 (𝟙 point)) ▷ fold
  exact ((congrArg (fun x => tensorHom₂ (η ≫ θ) x ▷ fold)
    (Category.comp_id (𝟙 (𝟙 point))).symm).trans
    (congrArg (· ▷ fold) (HomFunctor.tensorHom₂_comp _ _ _ _))).trans (comp_whiskerRight _ _ _)

/-- Two identities side by side are the identity, up to pastings. -/
theorem classOf_id_beside :
    classOf twists (tensorHom (𝟙 pair) (𝟙 point)) = classOf twists (𝟙 (tensorObj pair point)) :=
  MonoidalCategory.id_whiskerRight (MonoidalCategoryStruct.tensorObj letter letter) letter

/-- The elbows beside a point commute with turning the first two points, up to pastings. -/
theorem classOf_elbows_turnFirst :
    classOf twists (tensorHom (evHom ≫ coevHom) (𝟙 point) ≫ turnFirst) =
      classOf twists (turnFirst ≫ tensorHom (evHom ≫ coevHom) (𝟙 point)) := by
  change MonoidalCategoryStruct.whiskerRight (evClass ≫ coevClass) letter ≫
      MonoidalCategoryStruct.whiskerRight (BraidedCategory.braiding letter letter).hom letter =
    MonoidalCategoryStruct.whiskerRight (BraidedCategory.braiding letter letter).hom letter ≫
      MonoidalCategoryStruct.whiskerRight (evClass ≫ coevClass) letter
  refine (MonoidalCategory.comp_whiskerRight _ _ _).symm.trans
    (Eq.trans ?_ (MonoidalCategory.comp_whiskerRight _ _ _))
  refine congrArg (MonoidalCategoryStruct.whiskerRight · letter) ?_
  exact ((Category.assoc _ _ _).trans (congrArg (evClass ≫ ·) turn_classes.2)).trans
    ((congrArg (· ≫ coevClass) turn_classes.1.symm).trans (Category.assoc _ _ _))

section Slide

/-- The ends of the folded saddles, and those turned, have no loops. -/
theorem hasNoLoops_pieceEnds :
    (HasNoLoops twists pieceSource ∧ HasNoLoops twists pieceTarget) ∧
      HasNoLoops twists (turnFirst ≫ pieceSource) ∧ HasNoLoops twists (turnFirst ≫ pieceTarget) :=
  ⟨⟨hasNoLoops_foldLeft.of_cls classOf_foldLeft_turned,
      hasNoLoops_fold.of_cls classOf_pieceTarget⟩,
    hasNoLoops_foldLeft.of_cls (classOf_turnFirst_source.trans classOf_foldLeft_turned),
    hasNoLoops_turnedFold.of_cls (classOf_comp_left _ classOf_pieceTarget)⟩

/-- The band before the annulus, folded, is unchanged by turning the first two points. -/
theorem isConjugate_turn_band_annulus :
    IsConjugate twists (turnFirst ◁ (bandSource ≫ rightPiece saddleCell ≫ rightPiece saddleCell'))
      (bandSource ≫ rightPiece saddleCell ≫ rightPiece saddleCell') := by
  obtain ⟨⟨hA, hB⟩, hA', hC⟩ := hasNoLoops_pieceEnds
  let ω' := outerExchange ≫ turnFirst
  obtain ⟨iA, hiA⟩ := exists_isPastingIso_of_cls classOf_turnFirst_source.symm
  obtain ⟨iB, hiB⟩ := exists_isPastingIso_of_cls (p := twists) (f := pieceTarget)
    (g := ω' ≫ pieceSource) (classOf_pieceTarget.trans classOf_exchanged_ends.1.symm)
  obtain ⟨iC, hiC⟩ := exists_isPastingIso_of_cls (p := twists) (f := turnFirst ≫ pieceTarget)
    (g := ω' ≫ pieceTarget) ((classOf_comp_left turnFirst classOf_pieceTarget).trans
      classOf_exchanged_ends.2.symm)
  let q : pieceSource ⟶ pieceTarget := rightPiece saddleCell
  let q' : pieceTarget ⟶ pieceSource := rightPiece saddleCell'
  let W : ω' ≫ pieceSource ⟶ ω' ≫ pieceTarget := ω' ◁ rightPiece saddleCell
  let qC : pieceSource ⟶ turnFirst ≫ pieceTarget := iA.hom ≫ turnFirst ◁ q
  let qC' : turnFirst ≫ pieceTarget ⟶ pieceSource := turnFirst ◁ q' ≫ iA.inv
  let Wm : pieceTarget ⟶ turnFirst ≫ pieceTarget := iB.hom ≫ W ≫ iC.inv
  have hW : IsConjugate twists Wm W :=
    (isConjugate_pasting_comp hiB.hom _).trans (isConjugate_comp_pasting hiC.inv _)
  have hqC : IsConjugate twists qC (turnFirst ◁ q) := isConjugate_pasting_comp hiA.hom _
  have hqC' : IsConjugate twists qC' (turnFirst ◁ q') := isConjugate_comp_pasting hiA.inv _
  have mid {X : tensorObj pair point ⟶ point} (h : classOf twists X = classOf twists fold) :
      HasNoLoops twists (tensorHom (𝟙 pair) (𝟙 point) ≫ X) :=
    hB.of_cls (classOf_comp_left _ h)
  have top {X : tensorObj pair point ⟶ point} (h : classOf twists X = classOf twists fold) :
      HasNoLoops twists (tensorHom (evHom ≫ coevHom) (𝟙 point) ≫ X) :=
    hA.of_cls (classOf_comp_left _ h)
  have slotB (η : evHom ≫ coevHom ⟶ 𝟙 pair) :
      IsConjugate twists (slot η (ω' ≫ pieceSource)) (rightPiece η) :=
    isConjugate_slot_congr η classOf_exchanged_ends.1
  have top' : HasNoLoops twists (tensorHom (evHom ≫ coevHom) (𝟙 point) ≫ ω' ≫ pieceTarget) :=
    hA'.of_cls ((classOf_comp_left _ classOf_exchanged_ends.2).trans
      ((classOf_assoc _ _ _).symm.trans ((classOf_comp_right classOf_elbows_turnFirst fold).trans
        (classOf_assoc _ _ _))))
  have mid' : HasNoLoops twists (tensorHom (𝟙 pair) (𝟙 point) ≫ ω' ≫ pieceTarget) :=
    hasNoLoops_turnedFold.of_cls ((classOf_comp_left _ classOf_exchanged_ends.2).trans
      ((classOf_comp_right classOf_id_beside _).trans (classOf_id_comp _)))
  have slotC : IsConjugate twists (slot saddleCell (ω' ≫ pieceTarget)) (turnFirst ◁ q) :=
    (isConjugate_slot_congr _ classOf_exchanged_ends.2).trans
      (isConjugate_slot_turn isConjugate_turned_saddles.1)
  have slotC' : IsConjugate twists (slot saddleCell' (ω' ≫ pieceTarget)) (turnFirst ◁ q') :=
    (isConjugate_slot_congr _ classOf_exchanged_ends.2).trans
      (isConjugate_slot_turn isConjugate_turned_saddles.2)
  have hWid := isConjugate_id_beside W
  have hWec : IsConjugate twists (tensorHom (evHom ≫ coevHom) (𝟙 point) ◁ W) bandSource :=
    isConjugate_elbows_exchanged
  have S2 : q ≫ Wm = bandSource ≫ qC := by
    refine hA.eq_of_isConjugate hC ?_
    refine (IsConjugate.comp (mid classOf_exchanged_ends.1) (slotB _).symm
      (hW.trans hWid.symm)).trans ?_
    refine (IsConjugate.of_eq (whisker_exchange _ W).symm).trans ?_
    exact IsConjugate.comp hA hWec (slotC.trans hqC.symm)
  have S1 : q' ≫ bandSource = Wm ≫ qC' := by
    refine hB.eq_of_isConjugate hA ?_
    refine (IsConjugate.comp (top classOf_exchanged_ends.1)
      (isConjugate_slot_congr saddleCell' classOf_exchanged_ends.1).symm hWec.symm).trans ?_
    refine (IsConjugate.of_eq (whisker_exchange _ W).symm).trans ?_
    exact IsConjugate.comp hC (hWid.trans hW.symm) (slotC'.trans hqC'.symm)
  have e : bandSource ≫ qC ≫ qC' = bandSource ≫ q ≫ q' := by
    rw [← Category.assoc, ← S2, Category.assoc, ← S1]
    exact (Category.assoc _ _ _).symm.trans (bandSource_comm (q ≫ q')).symm
  refine IsConjugate.trans ?_ (IsConjugate.of_eq e)
  rw [Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  exact IsConjugate.comp hA isConjugate_turn_bandSource (IsConjugate.comp hC hqC.symm hqC'.symm)

/-- A band on the coevaluation before the annulus is unchanged by turning its first end. -/
theorem band_annulus_turn :
    evHom ◁ mobiusCoev ≫ saddleCell ≫ saddleCell' =
      evTurn.hom ▷ coevHom ≫ (α_ pairTurn evHom coevHom).hom ≫
        pairTurn ◁ (evHom ◁ mobiusCoev ≫ saddleCell ≫ saddleCell') ≫
          (α_ pairTurn evHom coevHom).inv ≫ evTurn.inv ▷ coevHom := by
  obtain ⟨⟨hA, hB⟩, -, -⟩ := hasNoLoops_pieceEnds
  let O := evHom ◁ mobiusCoev ≫ saddleCell ≫ saddleCell'
  let Y := bandSource ≫ rightPiece saddleCell ≫ rightPiece saddleCell'
  have hR : IsConjugate twists (rightPiece O) Y := by
    refine (IsConjugate.of_eq ((rightPiece_comp _ _).trans
      (congrArg (_ ≫ ·) (rightPiece_comp _ _)))).trans ?_
    exact IsConjugate.comp hA isConjugate_rightPiece_band
      (IsConjugate.comp hB (IsConjugate.refl _) (IsConjugate.refl _))
  have h : IsConjugate twists (rightPiece (pairTurn ◁ O)) (rightPiece O) :=
    ((IsConjugate.tensor_whiskerLeft _ _ point).whiskerRight _).trans
      ((IsConjugate.whisker_assoc _ _ _).trans ((hR.whiskerLeft _).trans
        (isConjugate_turn_band_annulus.trans hR.symm)))
  have hl : IsPastingOf twists (evTurn.hom ▷ coevHom ≫ (α_ pairTurn evHom coevHom).hom) :=
    (isPastingIso_turns.1.hom.whiskerRight coevHom).comp
      (isPastingIso_cohIso (.compAssoc pairTurn evHom coevHom)).inv
  have hr : IsPastingOf twists ((α_ pairTurn evHom coevHom).inv ≫ evTurn.inv ▷ coevHom) :=
    (isPastingIso_cohIso (.compAssoc pairTurn evHom coevHom)).hom.comp
      (isPastingIso_turns.1.inv.whiskerRight coevHom)
  have h' : O = (evTurn.hom ▷ coevHom ≫ (α_ pairTurn evHom coevHom).hom) ≫ pairTurn ◁ O ≫
      ((α_ pairTurn evHom coevHom).inv ≫ evTurn.inv ▷ coevHom) :=
    hasNoLoops_saddleEnds.2.eq_of_isConjugate hasNoLoops_saddleEnds.2
      (((isConjugate_bend _).trans
        ((((h.symm.tensor (IsConjugate.refl _)).whiskerLeft _).whiskerLeft _).trans
          (isConjugate_bend _).symm)).trans
        ((isConjugate_comp_pasting hr _).symm.trans (isConjugate_pasting_comp hl _).symm))
  exact h'.trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) rfl))

/-- The joining saddle, a turn and the separating saddle. -/
abbrev turnedAnnulus : 𝟙 pair ⟶ pairTurn ≫ 𝟙 pair :=
  saddleCell' ≫ evTurn.hom ▷ coevHom ≫ (α_ pairTurn evHom coevHom).hom ≫ pairTurn ◁ saddleCell

/-- The turned annulus, folded and closed in front, is two bands. -/
theorem isConjugate_closeFirst_annulus :
    IsConjugate twists (closeFirst ◁ rightPiece turnedAnnulus) (mobiusPoint ≫ mobiusPoint) := by
  obtain ⟨⟨hA, hB⟩, hA', hC⟩ := hasNoLoops_pieceEnds
  let ω' := outerExchange ≫ turnFirst
  let π := turnFirst ≫ outerExchange
  let q : pieceSource ⟶ pieceTarget := rightPiece saddleCell
  let q' : pieceTarget ⟶ pieceSource := rightPiece saddleCell'
  let W : ω' ≫ pieceTarget ⟶ ω' ≫ pieceSource := ω' ◁ rightPiece saddleCell'
  have hπ : classOf twists (π ≫ ω') = classOf twists (𝟙 (tensorObj pair point)) :=
    (classOf_assoc _ _ _).trans ((classOf_comp_left turnFirst
      ((classOf_assoc _ _ _).symm.trans ((classOf_comp_right classOf_outerExchange_twice _).trans
        (classOf_id_comp _)))).trans classOf_turnFirst_twice)
  have hgπ : classOf twists (closeFirst ≫ π) = classOf twists insertPair :=
    (classOf_assoc _ _ _).symm.trans ((classOf_comp_right classOf_closeFirst_turnFirst _).trans
      classOf_closeFirst_outerExchange)
  have hins : classOf twists (insertPair ≫ tensorHom (evHom ≫ coevHom) (𝟙 point)) =
      classOf twists closeFirst :=
    (classOf_comp_right classOf_closeFirst_outerExchange.symm _).trans
      ((classOf_assoc _ _ _).trans
        ((classOf_comp_left _ (classOf_comp_left _ classOf_elbows_beside)).trans
          ((classOf_comp_left _ ((classOf_assoc _ _ _).symm.trans
            (classOf_comp_right classOf_outerExchange_foldLeft _))).trans
              ((classOf_assoc _ _ _).symm.trans
                ((classOf_comp_right classOf_closeFirst_fold _).trans
                (classOf_id_comp _))))))
  obtain ⟨iA, hiA⟩ := exists_isPastingIso_of_cls classOf_turnFirst_source.symm
  obtain ⟨iπ, hiπ⟩ := exists_isPastingIso_of_cls hπ
  obtain ⟨iγ, hiγ⟩ := exists_isPastingIso_of_cls hgπ
  obtain ⟨iins, hiins⟩ := exists_isPastingIso_of_cls hins
  let first := π ◁ slot saddleCell' (ω' ≫ pieceTarget)
  let second := π ◁ (tensorHom (evHom ≫ coevHom) (𝟙 point) ◁ W)
  let qC : pieceSource ⟶ turnFirst ≫ pieceTarget := iA.hom ≫ turnFirst ◁ q
  have hqC : IsConjugate twists qC (turnFirst ◁ q) := isConjugate_pasting_comp hiA.hom _
  have hX : IsConjugate twists (rightPiece turnedAnnulus) (q' ≫ qC) := by
    refine (IsConjugate.of_eq (rightPiece_comp _ _)).trans
      (IsConjugate.comp hA (IsConjugate.refl _) ?_)
    have hl : IsPastingOf twists (evTurn.hom ▷ coevHom ≫ (α_ pairTurn evHom coevHom).hom) :=
      (isPastingIso_turns.1.hom.whiskerRight coevHom).comp
        (isPastingIso_cohIso (.compAssoc pairTurn evHom coevHom)).inv
    refine (isConjugate_rightPiece ((IsConjugate.of_eq (Category.assoc _ _ _).symm).trans
      (isConjugate_pasting_comp hl _))).trans ?_
    exact ((IsConjugate.tensor_whiskerLeft _ _ point).whiskerRight _).trans
      ((IsConjugate.whisker_assoc _ _ _).trans hqC.symm)
  have two : IsConjugate twists (q' ≫ qC) (first ≫ second) := by
    have hsq : first ≫ second = π ◁ (tensorHom (𝟙 pair) (𝟙 point) ◁ W) ≫
        π ◁ slot saddleCell' (ω' ≫ pieceSource) :=
      ((Bicategory.whiskerLeft_comp _ _ _).symm.trans
        (congrArg (π ◁ ·) (whisker_exchange _ W).symm)).trans (Bicategory.whiskerLeft_comp _ _ _)
    refine IsConjugate.trans ?_ (IsConjugate.of_eq hsq.symm)
    refine IsConjugate.comp ?_ ?_ ?_
    · refine hA.of_cls ((classOf_comp_left π ((classOf_comp_right classOf_id_beside _).trans
        (classOf_id_comp _))).trans ?_)
      exact (classOf_assoc _ _ _).symm.trans ((classOf_comp_right hπ _).trans (classOf_id_comp _))
    · exact (((isConjugate_id_beside W).whiskerLeft π).trans
        ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
          ((IsConjugate.congr_whiskerLeft hiπ _).trans (IsConjugate.id_whiskerLeft _)))).symm
    · refine hqC.trans (IsConjugate.trans ?_
        ((isConjugate_slot_congr saddleCell' classOf_exchanged_ends.1).whiskerLeft π).symm)
      exact (isConjugate_rightPiece_exchange.1.whiskerLeft turnFirst).trans
        (IsConjugate.comp_whiskerLeft _ _ _).symm
  refine ((hX.trans two).whiskerLeft closeFirst).trans ?_
  refine (IsConjugate.of_eq (Bicategory.whiskerLeft_comp _ _ _)).trans
    (IsConjugate.comp hasNoLoops_point ?_ ?_)
  · refine (((isConjugate_slot_congr saddleCell' classOf_exchanged_ends.2).trans
      (isConjugate_slot_turn isConjugate_turned_saddles.2)).whiskerLeft π |>.whiskerLeft
        closeFirst).trans ?_
    refine (IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.congr_whiskerLeft hiγ _).trans ?_)
    exact (IsConjugate.comp_whiskerLeft _ _ _).symm.trans isConjugate_mobiusPoint_saddles.2.symm
  · refine (IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.congr_whiskerLeft hiγ _).trans ?_)
    exact (IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.congr_whiskerLeft hiins _).trans isConjugate_closeFirst_exchanged.2)

/-- The joining and separating saddles with a turn between, closed, are two bands. -/
theorem turned_annulus_eq :
    (ρ_ coevHom).inv ≫ coevHom ◁ (turnedAnnulus ≫ (ρ_ pairTurn).hom) ≫ coevTurn.inv =
      mobiusCoev ≫ mobiusCoev := by
  have hm : IsConjugate twists (coevHom ◁ tensorHom₂ mobiusPoint (𝟙 (𝟙 point))) mobiusCoev :=
    ((isConjugate_pasting_comp isPastingIso_coevIdIso.inv _).trans
      (isConjugate_comp_pasting isPastingIso_coevIdIso.hom _)).symm
  refine hasNoLoops_coev.eq_of_isConjugate hasNoLoops_coev ?_
  refine (isConjugate_pasting_comp (isPastingIso_cohIso (.compId coevHom)).inv _).trans
    ((isConjugate_comp_pasting isPastingIso_turns.2.inv _).trans ?_)
  refine ((isConjugate_comp_pasting (isPastingIso_cohIso (.compId pairTurn)).hom
    turnedAnnulus).whiskerLeft coevHom).trans ?_
  refine ((isConjugate_bend turnedAnnulus).whiskerLeft coevHom).trans ?_
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_doubled_insert
  refine ((IsConjugate.comp_whiskerLeft _ _ _).symm.whiskerLeft coevHom).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans ?_)))
  refine ((IsConjugate.tensor_whiskerLeft _ _ point).symm.trans
    (isConjugate_closeFirst_annulus.tensor (IsConjugate.refl _))).whiskerLeft coevHom
      |>.trans ?_
  refine (IsConjugate.of_eq ?_).trans (IsConjugate.comp hasNoLoops_coev hm hm)
  exact (congrArg (coevHom ◁ ·) ((congrArg (tensorHom₂ (mobiusPoint ≫ mobiusPoint) ·)
    (Category.comp_id (𝟙 (𝟙 point))).symm).trans (HomFunctor.tensorHom₂_comp _ _ _ _))).trans
      (Bicategory.whiskerLeft_comp _ _ _)

end Slide

end Canon.Bord2.Unoriented
