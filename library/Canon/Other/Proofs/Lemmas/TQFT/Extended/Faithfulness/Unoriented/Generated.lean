import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.Crosscap

/-!
# 2-morphisms between closed 1-morphisms of the unoriented presentation

Every 2-morphism between endomorphisms of the unit in the bicategory of the unoriented
presentation is built from cup, cap, the saddles between the two elbows, the crosscap, coherence
cells, cusps and symmetry cells by composition and whiskering with endomorphisms of the unit. A
separating saddle closed up in a context is one between elbows, one after the cusp flip, or merged
with a crosscap; the joining saddle follows from it by the reversed cusp flip.

## Main results

* `Bord2.Unoriented.isClosedPasting_circleCells`: every such 2-morphism is generated.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free ClassCategory

/-- Good 2-morphisms for cusps, symmetry cells and circle cells. -/
abbrev IsCircleGood {a b : presentation.Free} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  IsGood twists IsCircleCell η

/-- A cusp or symmetry cell has an inverse one. -/
theorem exists_isPastingIso_twist {v w : Word Unit} {f g : Sentence Elbow v w} {η : Cell f g}
    (h : IsCuspOrTwist η) : ∃ i : Iso (C := Free.mk (P := presentation) v ⟶ Free.mk w) f g,
      i.hom = genCell η ∧ IsPastingIso twists i := by
  cases h with
  | cuspDeath =>
    exact ⟨⟨_, genCell .cuspBirth, presented_eq .cuspInversion,
      presented_eq .cuspInversion'⟩, rfl, .of .cuspDeath, .of .cuspBirth⟩
  | cuspBirth =>
    exact ⟨⟨_, genCell .cuspDeath, presented_eq .cuspInversion',
      presented_eq .cuspInversion⟩, rfl, .of .cuspBirth, .of .cuspDeath⟩
  | evUntwist =>
    exact ⟨⟨_, genCell .evTwist, presented_eq .evUntwistTwist,
      presented_eq .evTwistUntwist⟩, rfl, .of .evUntwist, .of .evTwist⟩
  | evTwist =>
    exact ⟨⟨_, genCell .evUntwist, presented_eq .evTwistUntwist,
      presented_eq .evUntwistTwist⟩, rfl, .of .evTwist, .of .evUntwist⟩
  | coevUntwist =>
    exact ⟨⟨_, genCell .coevTwist, presented_eq .coevUntwistTwist,
      presented_eq .coevTwistUntwist⟩, rfl, .of .coevUntwist, .of .coevTwist⟩
  | coevTwist =>
    exact ⟨⟨_, genCell .coevUntwist, presented_eq .coevTwistUntwist,
      presented_eq .coevUntwistTwist⟩, rfl, .of .coevTwist, .of .coevUntwist⟩

/-- Pastings of coherence cells, cusps and symmetry cells are invertible by such pastings. -/
theorem exists_isPastingIso_eq {a b : presentation.Free} {f g : a ⟶ b} {η : f ⟶ g}
    (h : IsPastingOf twists η) : ∃ i : f ≅ g, i.hom = η ∧ IsPastingIso twists i := by
  induction h with
  | of h => exact exists_isPastingIso_twist h
  | coh c => exact ⟨cohIso c, rfl, isPastingIso_cohIso c⟩
  | cohInv c => exact ⟨(cohIso c).symm, rfl, (isPastingIso_cohIso c).symm⟩
  | id f => exact ⟨Iso.refl f, rfl, .refl f⟩
  | comp _ _ ihη ihθ =>
    obtain ⟨i, rfl, hi⟩ := ihη
    obtain ⟨j, rfl, hj⟩ := ihθ
    exact ⟨i ≪≫ j, rfl, hi.trans hj⟩
  | whiskerLeft k _ ih =>
    obtain ⟨i, rfl, hi⟩ := ih
    exact ⟨whiskerLeftIso k i, rfl, hi.whiskerLeft k⟩
  | whiskerRight _ k ih =>
    obtain ⟨i, rfl, hi⟩ := ih
    exact ⟨whiskerRightIso i k, rfl, hi.whiskerRight k⟩
  | tensor _ _ ihη ihθ =>
    obtain ⟨i, rfl, hi⟩ := ihη
    obtain ⟨j, rfl, hj⟩ := ihθ
    exact ⟨tensorIso i j, rfl, hi.tensor hj⟩

variable {a b x : presentation.Free}

/-- A composite behind a 1-morphism is good if both parts are. -/
theorem isCircleGood_whiskerLeft_comp {k : x ⟶ a} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : IsCircleGood (k ◁ η)) (hθ : IsCircleGood (k ◁ θ)) : IsCircleGood (k ◁ (η ≫ θ)) :=
  Bicategory.whiskerLeft_comp k η θ ▸ hη.comp hθ

/-- A pasting in front may be removed. -/
theorem isCircleGood_of_pasting_comp {k : x ⟶ a} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : IsPastingOf twists η) (hg : IsCircleGood (k ◁ (η ≫ θ))) : IsCircleGood (k ◁ θ) := by
  obtain ⟨i, rfl, hi⟩ := exists_isPastingIso_eq hη
  have e : θ = i.inv ≫ i.hom ≫ θ := by simp
  rw [e]
  exact isCircleGood_whiskerLeft_comp (.pasting (hi.inv.whiskerLeft k)) hg

/-- A pasting behind may be removed. -/
theorem isCircleGood_of_comp_pasting {k : x ⟶ a} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hθ : IsPastingOf twists θ) (hg : IsCircleGood (k ◁ (η ≫ θ))) : IsCircleGood (k ◁ η) := by
  obtain ⟨i, rfl, hi⟩ := exists_isPastingIso_eq hθ
  have e : η = (η ≫ i.hom) ≫ i.inv := by simp
  rw [e]
  exact isCircleGood_whiskerLeft_comp hg (.pasting (hi.inv.whiskerLeft k))

/-- A 2-morphism of a pair behind a coevaluation is good if its closing by the elbows is
generated. -/
theorem isCircleGood_coev {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsClosedPasting twists IsCircleCell (coevHom ◁ (η ▷ evHom))) :
    IsCircleGood (coevHom ◁ η) :=
  IsGood.of_unit fun q => by
    obtain ⟨z, i, hi⟩ := exists_iso_ev q
    exact IsClosedPasting.of_isConjugate ((IsConjugate.congr_whiskerRight _ hi).trans
      ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
        ((IsConjugate.whisker_assoc _ _ _).whiskerRight z)))
      (h.whiskerRight z)

/-- A sentence out of the unit into a product with a point factors through the coevaluation. -/
theorem exists_iso_coev {w : presentation.Free} (h : unit ⟶ tensorObj point w) :
    ∃ (m : point ⟶ w) (i : h ≅ coevHom ≫ tensorHom (𝟙 point) m), IsPastingIso twists i := by
  obtain ⟨m, hm⟩ := isZigzag_classes.exists_eq_coev turn_classes.2
    (W := (⟨Free.mk w.word⟩ : ClassCategory TwistFree)) (classOf twists h)
  obtain ⟨m, rfl⟩ := Quotient.exists_rep m
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls (p := twists) (f := h)
    (g := coevHom ≫ tensorHom (𝟙 point) m) hm
  exact ⟨m, i, hi⟩

/-- A 2-morphism of a point is good if its closing by the elbows is generated. -/
theorem isCircleGood_point {u v : point ⟶ point} {η : u ⟶ v}
    (h : IsClosedPasting twists IsCircleCell
      (coevHom ◁ (tensorHom₂ η (𝟙 (𝟙 point)) ▷ evHom))) : IsCircleGood η := fun w s k => by
  obtain ⟨m, i, hi⟩ := exists_iso_coev s
  obtain ⟨z, j, hj⟩ := exists_iso_ev (tensorHom (𝟙 point) m ≫ k)
  exact IsClosedPasting.of_isConjugate
    ((IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans
      ((((IsConjugate.whisker_assoc _ _ _).symm.trans
        (((IsConjugate.tensor_id_slide η m).whiskerRight k).trans
          (IsConjugate.whiskerRight_comp _ _ _))).trans
        ((IsConjugate.congr_whiskerRight _ hj).trans
          (IsConjugate.whiskerRight_comp _ _ _).symm)).whiskerLeft _ |>.trans
            (IsConjugate.whisker_assoc _ _ _).symm)))
    (h.whiskerRight z)

/-- Two inserted pairs with the second removed are the first. -/
theorem classOf_doubleCoev_ev :
    classOf twists (doubleCoevSentence ≫ tensorHom (𝟙 pair) evHom) =
      classOf twists (coevHom ≫ (SymmetricMonoidalBicategoryData.rightUnitor pair).hom) :=
  (congrArg (· ≫ MonoidalCategoryStruct.whiskerLeft _ evClass) classOf_doubleCoev).trans
    isZigzag_classes.doubleCoev_evaluation

/-- Removing two pairs separately is removing the second and then the first. -/
theorem classOf_separate :
    classOf twists separateSentence =
      classOf twists (tensorHom (𝟙 pair) evHom ≫
        (tensorHom evHom (𝟙 unit) ≫ (SymmetricMonoidalBicategoryData.leftUnitor unit).hom)) :=
  MonoidalElbows.pairsSeparate_eq (C := ClassCategory TwistFree) evClass

/-- Removing the first of a pair and the unit is the evaluation. -/
theorem classOf_rightUnitor_ev :
    classOf twists ((SymmetricMonoidalBicategoryData.rightUnitor pair).hom ≫
      (tensorHom evHom (𝟙 unit) ≫ (SymmetricMonoidalBicategoryData.leftUnitor unit).hom)) =
      classOf twists evHom :=
  MonoidalElbows.rightUnitor_inv_evaluation (C := ClassCategory TwistFree) evClass

/-- Turning the second pair before the crossed removal is turning the first. -/
theorem classOf_turned :
    classOf twists turnedSentence =
      classOf twists (tensorHom (braiding point point) (𝟙 pair) ≫ crossedSentence) :=
  MonoidalElbows.turn_crossed (C := ClassCategory TwistFree) turn_classes.1

/-- A context removing the pairs separately closes a 2-morphism by the two elbows. -/
theorem isClosedPasting_separate {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsClosedPasting twists IsCircleCell (coevHom ◁ (η ▷ evHom))) :
    IsClosedPasting twists IsCircleCell
      (inContext pair doubleCoevSentence separateSentence η) := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_separate
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls classOf_doubleCoev_ev
  obtain ⟨k, hk⟩ := exists_isPastingIso_of_cls classOf_rightUnitor_ev
  refine IsClosedPasting.of_isConjugate ?_ h
  exact (((IsConjugate.congr_whiskerRight _ hi).trans
    ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
      (((IsConjugate.tensor_id_slide η evHom).symm.whiskerRight _).trans
        (IsConjugate.whisker_assoc _ _ _)))).whiskerLeft _).trans
    ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.congr_whiskerLeft hj _).trans
        ((IsConjugate.comp_whiskerLeft _ _ _).trans
          (((IsConjugate.whisker_assoc _ _ _).symm.trans
            ((IsConjugate.rightUnitor_whiskerRight η).symm.whiskerRight _ |>.trans
              ((IsConjugate.whiskerRight_comp _ _ _).trans
                (IsConjugate.congr_whiskerRight η hk)))).whiskerLeft _))))

/-- A context removing the pairs crossed is a context on three points. -/
theorem isClosedPasting_crossed {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsCircleGood (insertPair ◁ (tensorHom₂ η (𝟙 (𝟙 point)) ▷ fold))) :
    IsClosedPasting twists IsCircleCell
      (inContext pair doubleCoevSentence crossedSentence η) :=
  by
  let α := SymmetricMonoidalBicategoryData.associator pair point point
  let Y := tensorHom₂ η (𝟙 (𝟙 point)) ▷ fold
  have h₁ : IsConjugate twists
      (α.hom ◁ (tensorHom₂ η (𝟙 (𝟙 pair)) ▷ crossedSentence))
      (tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 point))) (𝟙 (𝟙 point)) ▷
        (tensorHom fold (𝟙 point) ≫ evHom)) :=
    ((IsConjugate.whiskerRight_comp _ α.inv _).symm.whiskerLeft _).trans
      ((IsConjugate.whisker_assoc _ _ _).symm.trans
        (((IsConjugate.whisker_assoc _ _ _).symm.trans
          (IsConjugate.tensor_id_id η point point).symm).whiskerRight _))
  have h₂ : IsConjugate twists
      (α.hom ◁ (tensorHom₂ η (𝟙 (𝟙 pair)) ▷ crossedSentence))
      (tensorHom₂ Y (𝟙 (𝟙 point)) ▷ evHom) :=
    h₁.trans ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
      ((IsConjugate.tensor_whiskerRight _ _ _).symm.whiskerRight _))
  have h₃ : IsConjugate twists
      (tensorHom insertPair (𝟙 point) ◁
        (α.hom ◁ (tensorHom₂ η (𝟙 (𝟙 pair)) ▷ crossedSentence)))
      (tensorHom₂ (insertPair ◁ Y) (𝟙 (𝟙 point)) ▷ evHom) :=
    (h₂.whiskerLeft _).trans ((IsConjugate.whisker_assoc _ _ _).symm.trans
      ((IsConjugate.tensor_whiskerLeft _ _ _).symm.whiskerRight _))
  exact IsClosedPasting.of_isConjugate
    (((IsConjugate.comp_whiskerLeft _ _ _).trans
      ((IsConjugate.comp_whiskerLeft _ _ _).whiskerLeft _)).trans (h₃.whiskerLeft coevHom))
    (h point coevHom evHom)

/-- A context turning and then crossing the pairs is a crossed context of the turned 2-morphism. -/
theorem isClosedPasting_turned {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsCircleGood (insertPair ◁
      (tensorHom₂ (η ▷ braiding point point) (𝟙 (𝟙 point)) ▷ fold))) :
    IsClosedPasting twists IsCircleCell
      (inContext pair doubleCoevSentence turnedSentence η) := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_turned
  exact IsClosedPasting.of_isConjugate
    (((IsConjugate.congr_whiskerRight _ hi).trans
      ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
        ((IsConjugate.tensor_whiskerRight η _ pair).symm.whiskerRight _))).whiskerLeft _)
    (isClosedPasting_crossed h)

/-- A 2-morphism of a pair is good if it is generated closed by the elbows and good beside a
point, folded, before and after turning. -/
theorem isCircleGood_pair {u v : pair ⟶ pair} {η : u ⟶ v}
    (h₁ : IsClosedPasting twists IsCircleCell (coevHom ◁ (η ▷ evHom)))
    (h₂ : IsCircleGood (insertPair ◁ (tensorHom₂ η (𝟙 (𝟙 point)) ▷ fold)))
    (h₃ : IsCircleGood (insertPair ◁
      (tensorHom₂ (η ▷ braiding point point) (𝟙 (𝟙 point)) ▷ fold))) :
    IsCircleGood η := fun w h k => by
  obtain ⟨m, i, hi⟩ := exists_iso_doubleCoev h
  obtain ⟨z, hz⟩ := exists_iso_pairs (tensorHom (𝟙 pair) m ≫ k)
  have e : IsConjugate twists (inContext w h k η)
      (inContext pair doubleCoevSentence (tensorHom (𝟙 pair) m ≫ k) η) :=
    (IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans
      (((IsConjugate.whisker_assoc _ _ _).symm.trans
        (((IsConjugate.tensor_id_slide η m).whiskerRight k).trans
          (IsConjugate.whiskerRight_comp _ _ _))).whiskerLeft _))
  refine IsClosedPasting.of_isConjugate e ?_
  have back : ∀ {K : tensorObj pair pair ⟶ unit} {j : tensorHom (𝟙 pair) m ≫ k ≅ K ≫ z},
      IsPastingIso twists j →
      IsClosedPasting twists IsCircleCell (inContext pair doubleCoevSentence K η) →
      IsClosedPasting twists IsCircleCell
        (inContext pair doubleCoevSentence (tensorHom (𝟙 pair) m ≫ k) η) := fun hj hK =>
    IsClosedPasting.of_isConjugate
      (((IsConjugate.congr_whiskerRight _ hj).whiskerLeft _).trans
        (((IsConjugate.whiskerRight_comp _ _ _).symm.whiskerLeft _).trans
          (IsConjugate.whisker_assoc _ _ _).symm))
      (hK.whiskerRight z)
  rcases hz with ⟨j, hj⟩ | ⟨j, hj⟩ | ⟨j, hj⟩
  · exact back hj (isClosedPasting_separate h₁)
  · exact back hj (isClosedPasting_crossed h₂)
  · exact back hj (isClosedPasting_turned h₃)

/-- An inserted pair, rebracketed, is the pair after a right unitor. -/
theorem classOf_insertPair_associator :
    classOf twists (insertPair ≫
        (SymmetricMonoidalBicategoryData.associator point point point).hom) =
      classOf twists ((SymmetricMonoidalBicategoryData.rightUnitor point).hom ≫
        tensorHom (𝟙 point) coevHom) :=
  MonoidalElbows.inserted_associator (C := ClassCategory TwistFree) letter coevClass

/-- A 2-morphism on the last two of three points, behind the inserted pair. -/
theorem isCircleGood_insert_right {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsCircleGood (coevHom ◁ η)) (r : tensorObj point (tensorObj point point) ⟶ point)
    {M : tensorHom (𝟙 point) u ⟶ tensorHom (𝟙 point) v}
    (hM : M = tensorHom₂ (𝟙 (𝟙 point)) η) :
    IsCircleGood (insertPair ◁
      ((SymmetricMonoidalBicategoryData.associator point point point).hom ◁ (M ▷ r))) := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_insertPair_associator
  subst hM
  exact IsGood.of_isConjugate ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
    ((IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans
      (((IsConjugate.whisker_assoc _ _ _).symm.trans
        ((IsConjugate.id_tensor_whiskerLeft _ _ _).symm.whiskerRight _)).whiskerLeft _))))
    (((IsGood.id_tensor _ h).whiskerRight _).whiskerLeft _)

/-- The separating saddle beside a point, folded behind an inserted pair. -/
theorem isCircleGood_saddle_fold :
    IsCircleGood (insertPair ◁
      (tensorHom₂ presentedCells.saddle.hom (𝟙 (𝟙 point)) ▷ fold)) := by
  have h : IsCircleGood (insertPair ◁ presentedCells.flipCuspSaddle) := by
    rw [presentedCells_flip]
    simp only [ElbowCells.flipSaddleCusp, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, tensorIso_inv, comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc]
    repeat' first
      | with_reducible apply IsGood.comp
      | exact isCircleGood_insert_right (isCircleGood_coev (.of .split)) _ rfl
      | exact IsGood.pasting (isPastingOf_cusps.1.1.whiskerLeft _ |>.whiskerLeft _)
      | exact .pasting (IsPastingOf.whiskerLeft _ (by repeat' constructor))
  simp only [ElbowCells.flipCuspSaddle, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorIso_hom, comp_whiskerRight, Category.assoc] at h
  iterate 9 replace h := isCircleGood_of_pasting_comp (by
    repeat' first | with_reducible exact isPastingOf_cusps.2.2 | constructor) h
  exact isCircleGood_of_comp_pasting (by repeat' constructor) h

/-- A pair inserted behind two points and folded with the second leaves the two points. -/
theorem classOf_bend :
    classOf twists ((SymmetricMonoidalBicategoryData.rightUnitor pair).hom ≫
        tensorHom (𝟙 pair) coevHom ≫
          (SymmetricMonoidalBicategoryData.associator pair point point).inv ≫
            tensorHom fold (𝟙 point)) = classOf twists (𝟙 pair) :=
  isZigzag_classes.insert_behind_fold turn_classes.2

/-- A 2-morphism of a pair is conjugate to itself beside a point, folded and bent back. -/
theorem isConjugate_bend {u v : pair ⟶ pair} (η : u ⟶ v) :
    IsConjugate twists η
      ((SymmetricMonoidalBicategoryData.rightUnitor pair).hom ◁
        ((tensorHom (𝟙 pair) coevHom ≫
            (SymmetricMonoidalBicategoryData.associator pair point point).inv) ◁
          tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 point)) ▷ fold) (𝟙 (𝟙 point)))) := by
  let α := SymmetricMonoidalBicategoryData.associator pair point point
  let F := tensorHom fold (𝟙 point)
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_bend.symm
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls (p := twists)
    (f := tensorHom (𝟙 pair) coevHom) (g := (tensorHom (𝟙 pair) coevHom ≫ α.inv) ≫ α.hom)
    (MonoidalElbows.rebracketed_twice (C := ClassCategory TwistFree)
      (MonoidalCategoryStruct.tensorObj letter letter) letter letter
      (classOf twists (tensorHom (𝟙 pair) coevHom)))
  have h₁ : IsConjugate twists (α.hom ◁ (tensorHom₂ η (𝟙 (𝟙 pair)) ▷ (α.inv ≫ F)))
      (tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 point))) (𝟙 (𝟙 point)) ▷ F) :=
    ((IsConjugate.whiskerRight_comp _ α.inv F).symm.whiskerLeft _).trans
      ((IsConjugate.whisker_assoc _ _ _).symm.trans
        (((IsConjugate.whisker_assoc _ _ _).symm.trans
          (IsConjugate.tensor_id_id η point point).symm).whiskerRight _))
  exact (IsConjugate.whiskerRight_id η).symm.trans
    ((IsConjugate.congr_whiskerRight η hi).trans
      ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
        (((IsConjugate.rightUnitor_whiskerRight η).whiskerRight _).trans
          ((IsConjugate.whisker_assoc _ _ _).trans
            (((IsConjugate.whiskerRight_comp _ _ _).symm.trans
              (((IsConjugate.tensor_id_slide η coevHom).symm.whiskerRight _).trans
                ((IsConjugate.whisker_assoc _ _ _).trans
                  ((IsConjugate.congr_whiskerLeft hj _).trans
                    ((IsConjugate.comp_whiskerLeft _ _ _).trans
                      ((h₁.trans (IsConjugate.tensor_whiskerRight _ _ _).symm).whiskerLeft
                        _)))))).whiskerLeft _)))))

/-- A 2-morphism of a pair is good if it is good beside a point, folded. -/
theorem isCircleGood_of_fold {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsCircleGood (tensorHom₂ η (𝟙 (𝟙 point)) ▷ fold)) : IsCircleGood η :=
  IsGood.of_isConjugate (isConjugate_bend η)
    (((IsGood.tensor_id_obj h point).whiskerLeft _).whiskerLeft _)

/-- The separating saddle is good. -/
theorem isCircleGood_saddle : IsCircleGood presentedCells.saddle.hom :=
  isCircleGood_pair (.of .merge) isCircleGood_saddle_fold
    (isCircleGood_point isClosedPasting_turnedPiece)

/-- The joining saddle is good. -/
theorem isCircleGood_saddle' : IsCircleGood presentedCells.saddle.inv := by
  apply isCircleGood_of_fold
  have h : IsCircleGood ((𝟙 _) ◁ presentedCells.flipSaddleCuspRev) := by
    rw [← presentedCells_flipRev]
    refine IsGood.whiskerLeft _ ?_
    simp only [ElbowCells.flipCuspSaddleRev, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, tensorIso_hom, comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc]
    repeat' with_reducible apply IsGood.comp
    all_goals first
      | with_reducible exact
          ((IsGood.id_tensor _ isCircleGood_saddle).whiskerRight _).whiskerLeft _
      | (refine IsGood.pasting ?_; repeat' constructor)
  simp only [ElbowCells.flipSaddleCuspRev, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorIso_inv, comp_whiskerRight, Category.assoc] at h
  iterate 2 replace h := isCircleGood_of_pasting_comp (by
    repeat' constructor) h
  exact IsGood.of_isConjugate (IsConjugate.id_whiskerLeft _).symm
    (isCircleGood_of_comp_pasting (by
      repeat' first | with_reducible exact isPastingOf_cusps.2.1 | constructor) h)

/-- The generators are good. -/
theorem isCircleGood_generator {v w : Word Unit} {f g : Sentence Elbow v w} (η : Cell f g) :
    IsCircleGood (genCell (x := Free.mk v) (y := Free.mk w) η) := by
  cases η with
  | cup => exact IsGood.of_unit fun q => (IsClosedPasting.of IsCircleCell.cup).whiskerRight q
  | cap => exact IsGood.of_unit fun q => (IsClosedPasting.of IsCircleCell.cap).whiskerRight q
  | saddle => exact isCircleGood_saddle
  | saddle' => exact isCircleGood_saddle'
  | cuspDeath => exact .pasting (.of .cuspDeath)
  | cuspBirth => exact .pasting (.of .cuspBirth)
  | evUntwist => exact .pasting (.of .evUntwist)
  | evTwist => exact .pasting (.of .evTwist)
  | coevUntwist => exact .pasting (.of .coevUntwist)
  | coevTwist => exact .pasting (.of .coevTwist)

/-- Every 2-morphism between closed 1-morphisms of the unoriented presentation is generated by
cup, cap, saddles between elbows, the crosscap, coherence cells, cusps and symmetry cells. -/
theorem isClosedPasting_circleCells {f g : (unit : presentation.Free) ⟶ unit} (η : f ⟶ g) :
    IsClosedPasting twists IsCircleCell η :=
  isClosedPasting_of_generators (fun η => isCircleGood_generator η) η

end Canon.Bord2.Unoriented
