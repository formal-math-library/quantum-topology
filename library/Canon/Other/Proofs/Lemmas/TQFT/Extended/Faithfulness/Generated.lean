import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.FlipCells

/-!
# 2-morphisms between closed 1-morphisms of the oriented presentation

Every 2-morphism between endomorphisms of the unit in the bicategory of the oriented presentation
is built from cup, cap, the saddles between the two elbows, coherence cells and cusps by
composition and whiskering with endomorphisms of the unit. A saddle closed up in a context is
reduced to one between two elbows: either directly, or after the cusp flip.

## Main definitions

* `Bord2.Oriented.IsCircleCell`: cup, cap and the two saddles between elbows.

## Main results

* `Bord2.Oriented.isClosedPasting_circleCells`: every such 2-morphism is generated.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free ClassCategory

/-- The birth and death of a circle and the saddles between two elbows. -/
inductive IsCircleCell : ∀ ⦃f g : (unit : presentation.Free) ⟶ unit⦄, (f ⟶ g) → Prop
  /-- A circle is born. -/
  | cup : IsCircleCell (f := 𝟙 unit) (g := coevHom ≫ evHom) (genCell .circleBirth)
  /-- A circle dies. -/
  | cap : IsCircleCell (f := coevHom ≫ evHom) (g := 𝟙 unit) (genCell .circleDeath)
  /-- Two circles merge. -/
  | merge : IsCircleCell (coevHom ◁
      ((genCell .saddle : evHom ≫ coevHom ⟶ 𝟙 pair) ▷ evHom))
  /-- A circle splits. -/
  | split : IsCircleCell (coevHom ◁
      ((genCell .saddle' : 𝟙 pair ⟶ evHom ≫ coevHom) ▷ evHom))

/-- Good 2-morphisms for the cusps and the circle cells. -/
abbrev IsCircleGood {a b : presentation.Free} {f g : a ⟶ b} (η : f ⟶ g) : Prop :=
  IsGood cusps IsCircleCell η

/-- A cusp has an inverse cusp. -/
theorem exists_isPastingIso_cusp {v w : Word Point} {f g : Sentence Elbow v w} {η : Cell f g}
    (h : IsCusp η) : ∃ i : Iso (C := Free.mk (P := presentation) v ⟶ Free.mk w) f g,
      i.hom = genCell η ∧ IsPastingIso cusps i := by
  cases h with
  | plusDeath =>
    exact ⟨⟨_, genCell .cuspPlusBirth, presented_eq .cuspInversionPlus,
      presented_eq .cuspInversionPlus'⟩, rfl, .of .plusDeath, .of .plusBirth⟩
  | plusBirth =>
    exact ⟨⟨_, genCell .cuspPlusDeath, presented_eq .cuspInversionPlus',
      presented_eq .cuspInversionPlus⟩, rfl, .of .plusBirth, .of .plusDeath⟩
  | minusDeath =>
    exact ⟨⟨_, genCell .cuspMinusBirth, presented_eq .cuspInversionMinus,
      presented_eq .cuspInversionMinus'⟩, rfl, .of .minusDeath, .of .minusBirth⟩
  | minusBirth =>
    exact ⟨⟨_, genCell .cuspMinusDeath, presented_eq .cuspInversionMinus',
      presented_eq .cuspInversionMinus⟩, rfl, .of .minusBirth, .of .minusDeath⟩

/-- Pastings of coherence cells and cusps are invertible by such pastings. -/
theorem exists_isPastingIso_eq {a b : presentation.Free} {f g : a ⟶ b} {η : f ⟶ g}
    (h : IsPastingOf cusps η) : ∃ i : f ≅ g, i.hom = η ∧ IsPastingIso cusps i := by
  induction h with
  | of h => exact exists_isPastingIso_cusp h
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

/-- A pasting behind a 1-morphism is good. -/
theorem isCircleGood_whiskerLeft_pasting (k : x ⟶ a) {f g : a ⟶ b} {η : f ⟶ g}
    (h : IsPastingOf cusps η) : IsCircleGood (k ◁ η) :=
  .pasting (h.whiskerLeft k)

/-- A pasting in front may be removed. -/
theorem isCircleGood_of_pasting_comp {k : x ⟶ a} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hη : IsPastingOf cusps η) (hg : IsCircleGood (k ◁ (η ≫ θ))) : IsCircleGood (k ◁ θ) := by
  obtain ⟨i, rfl, hi⟩ := exists_isPastingIso_eq hη
  have e : θ = i.inv ≫ i.hom ≫ θ := by simp
  rw [e]
  exact isCircleGood_whiskerLeft_comp (isCircleGood_whiskerLeft_pasting k hi.inv) hg

/-- A pasting behind may be removed. -/
theorem isCircleGood_of_comp_pasting {k : x ⟶ a} {f g h : a ⟶ b} {η : f ⟶ g} {θ : g ⟶ h}
    (hθ : IsPastingOf cusps θ) (hg : IsCircleGood (k ◁ (η ≫ θ))) : IsCircleGood (k ◁ η) := by
  obtain ⟨i, rfl, hi⟩ := exists_isPastingIso_eq hθ
  have e : η = (η ≫ i.hom) ≫ i.inv := by simp
  rw [e]
  exact isCircleGood_whiskerLeft_comp hg (isCircleGood_whiskerLeft_pasting k hi.inv)

/-- A 2-morphism of a pair behind a coevaluation is good if its closing by the elbows is
generated. -/
theorem isCircleGood_coev {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsClosedPasting cusps IsCircleCell (coevHom ◁ (η ▷ evHom))) :
    IsCircleGood (coevHom ◁ η) :=
  IsGood.of_unit fun q => by
    obtain ⟨z, i, hi⟩ := exists_iso_ev q
    exact IsClosedPasting.of_isConjugate ((IsConjugate.congr_whiskerRight _ hi).trans
      ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
        ((IsConjugate.whisker_assoc _ _ _).whiskerRight z)))
      (h.whiskerRight z)

/-- Two inserted pairs with the second removed are the first. -/
theorem classOf_doubleCoev_ev :
    classOf cusps (doubleCoevSentence ≫ tensorHom (𝟙 pair) evHom) =
      classOf cusps (coevHom ≫ (SymmetricMonoidalBicategoryData.rightUnitor pair).hom) :=
  isZigzag_classes.doubleCoev_evaluation

/-- Removing two pairs separately is removing the second and then the first. -/
theorem classOf_separate :
    classOf cusps separateSentence =
      classOf cusps (tensorHom (𝟙 pair) evHom ≫
        (tensorHom evHom (𝟙 unit) ≫ (SymmetricMonoidalBicategoryData.leftUnitor unit).hom)) :=
  MonoidalElbows.pairsSeparate_eq (C := ClassCategory CuspFree) evClass

/-- Removing the first of a pair and the unit is the evaluation. -/
theorem classOf_rightUnitor_ev :
    classOf cusps ((SymmetricMonoidalBicategoryData.rightUnitor pair).hom ≫
      (tensorHom evHom (𝟙 unit) ≫ (SymmetricMonoidalBicategoryData.leftUnitor unit).hom)) =
      classOf cusps evHom :=
  MonoidalElbows.rightUnitor_inv_evaluation (C := ClassCategory CuspFree) evClass

/-- A context removing the pairs separately closes a 2-morphism by the two elbows, up to
conjugation. -/
theorem isConjugate_separate {u v : pair ⟶ pair} (η : u ⟶ v) :
    IsConjugate cusps (inContext pair doubleCoevSentence separateSentence η)
      (coevHom ◁ (η ▷ evHom)) := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls classOf_separate
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls classOf_doubleCoev_ev
  obtain ⟨k, hk⟩ := exists_isPastingIso_of_cls classOf_rightUnitor_ev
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

/-- A context removing the pairs separately gives a 2-morphism generated in closed form when
closing by the two elbows does. -/
theorem isClosedPasting_separate {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsClosedPasting cusps IsCircleCell (coevHom ◁ (η ▷ evHom))) :
    IsClosedPasting cusps IsCircleCell
      (inContext pair doubleCoevSentence separateSentence η) :=
  IsClosedPasting.of_isConjugate (isConjugate_separate η) h

/-- The insertion of a turned pair after the positive point. -/
abbrev insertTurned : posPt ⟶ tensorObj (tensorObj posPt negPt) posPt :=
  (SymmetricMonoidalBicategoryData.rightUnitor posPt).hom ≫
    tensorHom (𝟙 posPt) (coevHom ≫ braiding posPt negPt) ≫
    (SymmetricMonoidalBicategoryData.associator posPt negPt posPt).inv

/-- A context removing the pairs crossed is a context on three strands. -/
theorem isClosedPasting_crossed {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsCircleGood (insertTurned ◁ (tensorHom₂ η (𝟙 (𝟙 posPt)) ▷
      ElbowCells.foldRight (braiding negPt posPt ≫ evHom)))) :
    IsClosedPasting cusps IsCircleCell
      (inContext pair doubleCoevSentence crossedSentence η) :=
  by
  let α := SymmetricMonoidalBicategoryData.associator pair posPt negPt
  let fold : tensorObj (tensorObj posPt negPt) posPt ⟶ posPt :=
    ElbowCells.foldRight (braiding negPt posPt ≫ evHom)
  let Y := tensorHom₂ η (𝟙 (𝟙 posPt)) ▷ fold
  have h₁ : IsConjugate cusps
      (α.hom ◁ (tensorHom₂ η (𝟙 (𝟙 pair)) ▷ crossedSentence))
      (tensorHom₂ (tensorHom₂ η (𝟙 (𝟙 posPt))) (𝟙 (𝟙 negPt)) ▷
        (tensorHom fold (𝟙 negPt) ≫ evHom)) :=
    ((IsConjugate.whiskerRight_comp _ α.inv _).symm.whiskerLeft _).trans
      ((IsConjugate.whisker_assoc _ _ _).symm.trans
        (((IsConjugate.whisker_assoc _ _ _).symm.trans
          (IsConjugate.tensor_id_id η posPt negPt).symm).whiskerRight _))
  have h₂ : IsConjugate cusps
      (α.hom ◁ (tensorHom₂ η (𝟙 (𝟙 pair)) ▷ crossedSentence))
      (tensorHom₂ Y (𝟙 (𝟙 negPt)) ▷ evHom) :=
    h₁.trans ((IsConjugate.whiskerRight_comp _ _ _).symm.trans
      ((IsConjugate.tensor_whiskerRight _ _ _).symm.whiskerRight _))
  have h₃ : IsConjugate cusps
      (tensorHom insertTurned (𝟙 negPt) ◁
        (α.hom ◁ (tensorHom₂ η (𝟙 (𝟙 pair)) ▷ crossedSentence)))
      (tensorHom₂ (insertTurned ◁ Y) (𝟙 (𝟙 negPt)) ▷ evHom) :=
    (h₂.whiskerLeft _).trans ((IsConjugate.whisker_assoc _ _ _).symm.trans
      ((IsConjugate.tensor_whiskerLeft _ _ _).symm.whiskerRight _))
  exact IsClosedPasting.of_isConjugate
    (((IsConjugate.comp_whiskerLeft _ _ _).trans
      ((IsConjugate.comp_whiskerLeft _ _ _).whiskerLeft _)).trans (h₃.whiskerLeft coevHom))
    (h negPt coevHom evHom)

/-- The turned zigzag of the positive point is the zigzag, by coherence cells. -/
theorem isPastingIso_turnedZigzag :
    IsPastingIso cusps (zigzagSndCongr (Iso.refl (braiding negPt posPt ≫ evHom))
      (coevBraidTwice coevHom) ≪≫ zigzagFlip evHom (coevHom ≫ braiding posPt negPt)) :=
  let e := Free.ofHom (P := cuspPresentation) (a := .tensor plusWord minusWord) Elbow.ev
  let c := Free.ofHom (P := cuspPresentation) (b := .tensor plusWord minusWord) Elbow.coev
  let p₀ : CuspFree := ⟨plusWord⟩
  let m₀ : CuspFree := ⟨minusWord⟩
  let i := zigzagSndCongr (a := m₀) (b := p₀) (Iso.refl (braiding m₀ p₀ ≫ e)) (coevBraidTwice c)
    ≪≫ zigzagFlip e (c ≫ braiding p₀ m₀)
  ⟨isPastingOf_includeCell (P := presentation) (p := cusps) (a := posPt) (b := posPt) i.hom,
    isPastingOf_includeCell (P := presentation) (p := cusps) (a := posPt) (b := posPt) i.inv⟩

/-- The cusps on the zigzag of the positive point and on the turned zigzag are pastings. -/
theorem isPastingOf_cuspFst :
    (IsPastingOf cusps presentedCells.cuspFst.hom ∧ IsPastingOf cusps presentedCells.cuspFst.inv) ∧
      IsPastingOf cusps presentedCells.cuspFst'.hom ∧
        IsPastingOf cusps presentedCells.cuspFst'.inv :=
  ⟨⟨.of .plusDeath, .of .plusBirth⟩,
    isPastingIso_turnedZigzag.hom.comp (.comp (.of .plusDeath) (.id _)),
    (IsPastingOf.id _).comp (.comp (.of .plusBirth) isPastingIso_turnedZigzag.inv)⟩

/-- The saddle behind an inserted turned pair. -/
theorem isCircleGood_turned_saddle :
    IsCircleGood ((coevHom ≫ braiding posPt negPt) ◁ presentedCells.saddle'.inv) ∧
      IsCircleGood ((coevHom ≫ braiding posPt negPt) ◁ presentedCells.saddle'.hom) := by
  obtain ⟨i, hi⟩ : ∃ i : (coevHom ≫ braiding posPt negPt) ≫ braiding negPt posPt ≅ coevHom,
      IsPastingIso cusps i :=
    exists_isPastingIso_of_cls (MonoidalElbows.turn_turn (C := ClassCategory CuspFree) coevClass)
  have key : ∀ {u v : pair ⟶ pair} (η : u ⟶ v),
      IsClosedPasting cusps IsCircleCell (coevHom ◁ (η ▷ evHom)) →
      IsCircleGood ((coevHom ≫ braiding posPt negPt) ◁
        (braiding negPt posPt ◁ (η ▷ braiding posPt negPt))) := fun η h =>
    IsGood.of_isConjugate ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
      ((IsConjugate.congr_whiskerLeft hi _).trans (IsConjugate.whisker_assoc _ _ _).symm))
      ((isCircleGood_coev h).whiskerRight _)
  constructor <;>
    simp only [CellPair.hom, CellPair.inv, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom, Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      Category.assoc] <;>
    repeat' first
      | exact key _ (.of .split)
      | exact key _ (.of .merge)
      | apply isCircleGood_whiskerLeft_comp
      | apply isCircleGood_whiskerLeft_pasting
      | constructor

/-- A 2-morphism on the last two of three strands, behind the inserted pair. -/
theorem isCircleGood_insert_right {u v : tensorObj negPt posPt ⟶ tensorObj negPt posPt}
    {η : u ⟶ v} (h : IsCircleGood ((coevHom ≫ braiding posPt negPt) ◁ η))
    (r : tensorObj posPt (tensorObj negPt posPt) ⟶ posPt)
    {M : tensorHom (𝟙 posPt) u ⟶ tensorHom (𝟙 posPt) v}
    (hM : M = tensorHom₂ (𝟙 (𝟙 posPt)) η) :
    IsCircleGood (insertTurned ◁
      ((SymmetricMonoidalBicategoryData.associator posPt negPt posPt).hom ◁ (M ▷ r))) := by
  obtain ⟨i, hi⟩ : ∃ i : insertTurned ≫
        (SymmetricMonoidalBicategoryData.associator posPt negPt posPt).hom ≅
      (SymmetricMonoidalBicategoryData.rightUnitor posPt).hom ≫
        tensorHom (𝟙 posPt) (coevHom ≫ braiding posPt negPt),
      IsPastingIso cusps i :=
    exists_isPastingIso_of_cls (MonoidalElbows.insertion_associator (C := ClassCategory CuspFree) _
      coevClass)
  subst hM
  exact IsGood.of_isConjugate ((IsConjugate.comp_whiskerLeft _ _ _).symm.trans
    ((IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans
      (((IsConjugate.whisker_assoc _ _ _).symm.trans
        ((IsConjugate.id_tensor_whiskerLeft _ _ _).symm.whiskerRight _)).whiskerLeft _))))
    (((IsGood.id_tensor _ h).whiskerRight _).whiskerLeft _)

/-- The separating saddle beside the positive point, followed by the folding to the right. -/
theorem isCircleGood_saddle_foldRight :
    IsCircleGood (insertTurned ◁ (tensorHom₂ presentedCells.saddle.hom (𝟙 (𝟙 posPt)) ▷
      ElbowCells.foldRight (braiding negPt posPt ≫ evHom))) := by
  have h : IsCircleGood (insertTurned ◁ presentedCells.flipCuspSaddle) := by
    rw [presentedCells_flip]
    simp only [ElbowCells.flipSaddleCusp, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom,
      Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, tensorIso_inv, comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc]
    repeat' first
      | with_reducible apply IsGood.comp
      | exact isCircleGood_insert_right isCircleGood_turned_saddle.1 _ rfl
      | apply isCircleGood_whiskerLeft_pasting
      | constructor
  simp only [ElbowCells.flipCuspSaddle, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom,
    Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorIso_hom, comp_whiskerRight, Category.assoc] at h
  iterate 9 replace h := isCircleGood_of_pasting_comp (by
    repeat' first | with_reducible exact isPastingOf_cuspFst.2.2 | constructor) h
  exact isCircleGood_of_comp_pasting (by
    repeat' constructor) h

set_option maxHeartbeats 400000 in
-- Each structure cell of the long pasting is recognised as a coherence cell or an inverse of one.
/-- The joining saddle beside the positive point, followed by the folding to the right. -/
theorem isCircleGood_saddle'_foldRight :
    IsCircleGood (insertTurned ◁ (tensorHom₂ presentedCells.saddle.inv (𝟙 (𝟙 posPt)) ▷
      ElbowCells.foldRight (braiding negPt posPt ≫ evHom))) := by
  have h : IsCircleGood (insertTurned ◁ presentedCells.flipSaddleCuspRev) := by
    rw [← presentedCells_flipRev]
    simp only [ElbowCells.flipCuspSaddleRev, bicategoricalComp, BicategoricalCoherence.iso,
      Iso.trans_hom,
      Iso.symm_hom, Iso.refl_hom, whiskerLeftIso_hom,
      whiskerRightIso_hom, tensorIso_hom, comp_whiskerRight,
      Bicategory.whiskerLeft_comp, Category.assoc]
    repeat' first
      | with_reducible apply IsGood.comp
      | exact isCircleGood_insert_right isCircleGood_turned_saddle.2 _ rfl
      | apply isCircleGood_whiskerLeft_pasting
      | constructor
  simp only [ElbowCells.flipSaddleCuspRev, bicategoricalComp, BicategoricalCoherence.iso,
    Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom, tensorIso_inv, comp_whiskerRight, Category.assoc] at h
  iterate 2 replace h := isCircleGood_of_pasting_comp (by
    repeat' constructor) h
  refine isCircleGood_of_comp_pasting ?_ h
  repeat' with_reducible apply IsPastingOf.comp
  all_goals first
    | exact isPastingOf_cuspFst.2.1.whiskerLeft _
    | repeat' constructor

/-- A 2-morphism of a pair is good if it is generated closed by the elbows and if beside the
positive point, folded, it is good. -/
theorem isCircleGood_pair {u v : pair ⟶ pair} {η : u ⟶ v}
    (h₁ : IsClosedPasting cusps IsCircleCell (coevHom ◁ (η ▷ evHom)))
    (h₂ : IsCircleGood (insertTurned ◁ (tensorHom₂ η (𝟙 (𝟙 posPt)) ▷
      ElbowCells.foldRight (braiding negPt posPt ≫ evHom)))) : IsCircleGood η := fun w h k => by
  obtain ⟨m, i, hi⟩ := exists_iso_doubleCoev h
  obtain ⟨z, hz⟩ := exists_iso_pairs (tensorHom (𝟙 pair) m ≫ k)
  have e : IsConjugate cusps (inContext w h k η)
      (inContext pair doubleCoevSentence (tensorHom (𝟙 pair) m ≫ k) η) :=
    (IsConjugate.congr_whiskerLeft hi _).trans ((IsConjugate.comp_whiskerLeft _ _ _).trans
      (((IsConjugate.whisker_assoc _ _ _).symm.trans
        (((IsConjugate.tensor_id_slide η m).whiskerRight k).trans
          (IsConjugate.whiskerRight_comp _ _ _))).whiskerLeft _))
  refine IsClosedPasting.of_isConjugate e ?_
  have back : ∀ (K : tensorObj pair pair ⟶ unit),
      IsConjugate cusps (inContext pair doubleCoevSentence (K ≫ z) η)
        (inContext pair doubleCoevSentence K η ▷ z) := fun K =>
    ((IsConjugate.whiskerRight_comp _ _ _).symm.whiskerLeft _).trans
      (IsConjugate.whisker_assoc _ _ _).symm
  rcases hz with ⟨j, hj⟩ | ⟨j, hj⟩
  · exact IsClosedPasting.of_isConjugate
      (((IsConjugate.congr_whiskerRight _ hj).whiskerLeft _).trans (back _))
      ((isClosedPasting_separate h₁).whiskerRight z)
  · exact IsClosedPasting.of_isConjugate
      (((IsConjugate.congr_whiskerRight _ hj).whiskerLeft _).trans (back _))
      ((isClosedPasting_crossed h₂).whiskerRight z)

/-- The generators are good. -/
theorem isCircleGood_generator {v w : Word Point} {f g : Sentence Elbow v w} (η : Cell f g) :
    IsCircleGood (genCell (x := Free.mk v) (y := Free.mk w) η) := by
  cases η with
  | circleBirth => exact IsGood.of_unit fun q =>
      (IsClosedPasting.of IsCircleCell.cup).whiskerRight q
  | circleDeath => exact IsGood.of_unit fun q =>
      (IsClosedPasting.of IsCircleCell.cap).whiskerRight q
  | saddle => exact isCircleGood_pair (.of .merge) isCircleGood_saddle_foldRight
  | saddle' => exact isCircleGood_pair (.of .split) isCircleGood_saddle'_foldRight
  | cuspPlusDeath => exact .pasting (.of .plusDeath)
  | cuspPlusBirth => exact .pasting (.of .plusBirth)
  | cuspMinusDeath => exact .pasting (.of .minusDeath)
  | cuspMinusBirth => exact .pasting (.of .minusBirth)

/-- Every 2-morphism between closed 1-morphisms of the oriented presentation is generated by cup,
cap, saddles between elbows, coherence cells and cusps. -/
theorem isClosedPasting_circleCells {f g : (unit : presentation.Free) ⟶ unit} (η : f ⟶ g) :
    IsClosedPasting cusps IsCircleCell η :=
  isClosedPasting_of_generators (fun η => isCircleGood_generator η) η

end Canon.Bord2.Oriented
