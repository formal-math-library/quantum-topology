import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.CircleTwistHom

/-!
# Saddles on three points

Three points have three pairings with a fourth, and a saddle beside a point, folded, joins two of
them. Exchanging the outer points or the first two permutes the pairings, and by the cusp flips
and the symmetry of the saddles it permutes the saddles. None of the pairings has loops of
pastings.

## Main definitions

* `Bord2.Unoriented.slot`: a 2-morphism of a pair beside a point, before a 1-morphism.
* `Bord2.Unoriented.turnFirst`, `Bord2.Unoriented.closeFirst`.

## Main results

* `Bord2.Unoriented.isConjugate_rightPiece_exchange`, `Bord2.Unoriented.isConjugate_slot_turn`.
* `Bord2.Unoriented.hasNoLoops_fold`, `Bord2.Unoriented.hasNoLoops_point`,
  `Bord2.Unoriented.hasNoLoops_coev`.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalBicategory
  SymmetricMonoidalComputad SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free
  ClassCategory

/-- The separating saddle. -/
abbrev saddleCell : evHom ≫ coevHom ⟶ 𝟙 pair := presentedCells.saddle.hom

/-- The joining saddle. -/
abbrev saddleCell' : 𝟙 pair ⟶ evHom ≫ coevHom := presentedCells.saddle.inv

/-- The first two of three points are exchanged. -/
abbrev turnFirst : tensorObj pair point ⟶ tensorObj pair point := tensorHom pairTurn (𝟙 point)

/-- A pair is inserted in front of the point. -/
abbrev closeFirst : point ⟶ tensorObj pair point :=
  (SymmetricMonoidalBicategoryData.leftUnitor point).inv ≫ tensorHom coevHom (𝟙 point)

/-- A 2-morphism of a pair beside a point, before a 1-morphism of three points. -/
abbrev slot {u v : pair ⟶ pair} (η : u ⟶ v) (V : tensorObj pair point ⟶ point) :
    tensorHom u (𝟙 point) ≫ V ⟶ tensorHom v (𝟙 point) ≫ V :=
  tensorHom₂ η (𝟙 (𝟙 point)) ▷ V

/-- Whiskering by a right adjoint after the unit is injective on endomorphisms of the left
adjoint. -/
theorem eq_of_whiskerRight_eq {B : Type*} [Bicategory B] {a b : B} {c : a ⟶ b} {e : b ⟶ a}
    (adj : c ⊣ e) {ψ ψ' : c ⟶ c} (w : adj.unit ≫ ψ ▷ e = adj.unit ≫ ψ' ▷ e) : ψ = ψ' := by
  have key : ∀ χ : c ⟶ c, χ =
      𝟙 c ⊗≫ (adj.unit ≫ χ ▷ e) ▷ c ⊗≫ c ◁ adj.counit ⊗≫ 𝟙 c := fun χ => by
    calc χ = 𝟙 c ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ χ := by rw [adj.left_triangle]; bicategory
      _ = 𝟙 c ⊗≫ adj.unit ▷ c ⊗≫ (c ◁ adj.counit ≫ χ ▷ 𝟙 b) ⊗≫ 𝟙 c := by
          dsimp [leftZigzag]; bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  rw [key ψ, w, ← key]

/-- A 2-morphism conjugated twice is itself. -/
theorem eq_conj_self {C : Type*} [Category C] {X Y : C} (i : X ≅ Y) (f : Y ⟶ Y) :
    f = i.inv ≫ ((i.hom ≫ f) ≫ i.inv) ≫ i.hom := by
  simp

/-- A whiskering by an identity, conjugated by unitors, is the 2-morphism. -/
theorem leftUnitor_conj_eq {B : Type*} [Bicategory B] {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (λ_ f).inv ≫ (𝟙 a ◁ η) ≫ (λ_ g).hom = η := by
  simp

section Classes

/-- The exchanged first pairing is the second, up to pastings. -/
theorem classOf_outerExchange_foldLeft :
    classOf twists (outerExchange ≫ ElbowCells.foldLeft (a := point) evHom) =
      classOf twists fold :=
  MonoidalElbows.mirror_fold (C := ClassCategory TwistFree) turn_classes.1

/-- The exchange of the outer points keeps their pairing, up to pastings. -/
theorem classOf_outerExchange_turned :
    classOf twists (outerExchange ≫ turnFirst ≫ fold) = classOf twists (turnFirst ≫ fold) :=
  MonoidalElbows.mirror_outer (C := ClassCategory TwistFree) turn_classes.1

/-- A pair in front, exchanged, is a pair behind, up to pastings. -/
theorem classOf_closeFirst_outerExchange :
    classOf twists (closeFirst ≫ outerExchange) = classOf twists insertPair :=
  (Category.assoc _ _ _).trans
    (MonoidalElbows.insert_mirror (C := ClassCategory TwistFree) turn_classes.2)

/-- An inserted and turned pair is kept by the exchange of the outer points, up to pastings. -/
theorem classOf_insertPair_turn_outerExchange :
    classOf twists (insertPair ≫ turnFirst ≫ outerExchange) =
      classOf twists (insertPair ≫ turnFirst) :=
  MonoidalElbows.insert_turn_mirror (C := ClassCategory TwistFree) turn_classes.2

/-- The elbows beside a point, folded, are the first pairing, up to pastings. -/
theorem classOf_foldLeft_turned :
    classOf twists (tensorHom (evHom ≫ coevHom) (𝟙 point) ≫ fold) =
      classOf twists (ElbowCells.foldLeft (a := point) evHom) :=
  isZigzag_classes.turned_fold turn_classes.2

/-- A pair removed and inserted in front, up to pastings. -/
theorem classOf_elbows_beside :
    classOf twists (tensorHom (evHom ≫ coevHom) (𝟙 point)) =
      classOf twists (ElbowCells.foldLeft (a := point) evHom ≫ closeFirst) := by
  change MonoidalCategoryStruct.whiskerRight (evClass ≫ coevClass) letter =
    (MonoidalCategoryStruct.whiskerRight evClass letter ≫
        (MonoidalCategoryStruct.leftUnitor letter).hom) ≫
      (MonoidalCategoryStruct.leftUnitor letter).inv ≫
        MonoidalCategoryStruct.whiskerRight coevClass letter
  simp

/-- A pair in front, folded, is the point, up to pastings. -/
theorem classOf_closeFirst_fold :
    classOf twists (closeFirst ≫ fold) = classOf twists (𝟙 point) := by
  have h := isZigzag_classes.snd
  rw [turn_classes.2] at h
  exact (Category.assoc _ _ _).trans h

/-- A turned elbow pair in front is the elbow pair, up to pastings. -/
theorem classOf_closeFirst_turnFirst :
    classOf twists (closeFirst ≫ turnFirst) = classOf twists closeFirst := by
  change ((MonoidalCategoryStruct.leftUnitor letter).inv ≫
      MonoidalCategoryStruct.whiskerRight coevClass letter) ≫
        MonoidalCategoryStruct.whiskerRight (BraidedCategory.braiding letter letter).hom letter =
    (MonoidalCategoryStruct.leftUnitor letter).inv ≫
      MonoidalCategoryStruct.whiskerRight coevClass letter
  rw [Category.assoc, ← MonoidalCategory.comp_whiskerRight, turn_classes.2]

/-- Turning the first two points twice is the identity, up to pastings. -/
theorem classOf_turnFirst_twice :
    classOf twists (turnFirst ≫ turnFirst) = classOf twists (𝟙 (tensorObj pair point)) := by
  change MonoidalCategoryStruct.whiskerRight (BraidedCategory.braiding letter letter).hom letter ≫
      MonoidalCategoryStruct.whiskerRight (BraidedCategory.braiding letter letter).hom letter = _
  rw [← MonoidalCategory.comp_whiskerRight, SymmetricCategory.symmetry,
    MonoidalCategory.id_whiskerRight]
  rfl

/-- Two pairs are inserted alike, up to pastings. -/
theorem classOf_doubled_insert :
    classOf twists (coevHom ≫ ((SymmetricMonoidalBicategoryData.rightUnitor pair).hom ≫
        tensorHom (𝟙 pair) coevHom ≫
          (SymmetricMonoidalBicategoryData.associator pair point point).inv)) =
      classOf twists (coevHom ≫ tensorHom closeFirst (𝟙 point)) :=
  MonoidalElbows.doubled_insert (C := ClassCategory TwistFree) coevClass

/-- A pairing beside the second of two pairings removes two pairs separately, up to pastings. -/
theorem classOf_id_fold_ev :
    classOf twists (tensorHom (𝟙 point) fold ≫ evHom) =
      classOf twists ((tensorHom (𝟙 point)
          (SymmetricMonoidalBicategoryData.associator point point point).hom ≫
        (SymmetricMonoidalBicategoryData.associator point point pair).inv) ≫ separateSentence) :=
  MonoidalElbows.whiskerLeft_fold (C := ClassCategory TwistFree) evClass

end Classes

/-- A 2-morphism before pasted-isomorphic 1-morphisms gives conjugates. -/
theorem isConjugate_slot_congr {u v : pair ⟶ pair} (η : u ⟶ v)
    {V V' : tensorObj pair point ⟶ point} (h : classOf twists V = classOf twists V') :
    IsConjugate twists (slot η V) (slot η V') := by
  obtain ⟨i, hi⟩ := exists_isPastingIso_of_cls h
  exact IsConjugate.congr_whiskerRight _ hi

/-- A 2-morphism unchanged by turning, before the turned fold, is the turned piece. -/
theorem isConjugate_slot_turn {u v : pair ⟶ pair} {η : u ⟶ v}
    (h : IsConjugate twists (pairTurn ◁ (η ▷ pairTurn)) η) :
    IsConjugate twists (slot η (turnFirst ≫ fold)) (turnFirst ◁ rightPiece η) :=
  (IsConjugate.whiskerRight_comp _ _ _).symm.trans
    (((IsConjugate.tensor_whiskerRight η pairTurn point).symm.whiskerRight fold).trans
      ((isConjugate_rightPiece (isConjugate_turn_turn (η ▷ pairTurn))).trans
        (((IsConjugate.tensor_whiskerLeft _ _ point).whiskerRight _).trans
          ((IsConjugate.whisker_assoc _ _ _).trans
            ((isConjugate_rightPiece h).whiskerLeft _)))))

/-- Both saddles are unchanged by turning, up to pastings. -/
theorem isConjugate_turned_saddles :
    IsConjugate twists (pairTurn ◁ (saddleCell ▷ pairTurn)) saddleCell ∧
      IsConjugate twists (pairTurn ◁ (saddleCell' ▷ pairTurn)) saddleCell' :=
  ⟨isConjugate_turned_saddle isConjugate_turned_saddle', isConjugate_turned_saddle'⟩

/-- Exchanging the outer points exchanges the pieces of the two saddles. -/
theorem isConjugate_rightPiece_exchange :
    IsConjugate twists (rightPiece saddleCell) (outerExchange ◁ rightPiece saddleCell') ∧
      IsConjugate twists (rightPiece saddleCell') (outerExchange ◁ rightPiece saddleCell) :=
  ⟨isConjugate_flip.trans ((isConjugate_leftPiece _).trans
      ((isConjugate_rightPiece isConjugate_turned_saddles.2).whiskerLeft _)),
    isConjugate_flipRev.symm.trans ((isConjugate_leftPiece _).trans
      ((isConjugate_rightPiece isConjugate_turned_saddles.1).whiskerLeft _))⟩

section Loops

/-- A 1-morphism into the point has no loops if the point beside it, paired, has none. -/
theorem hasNoLoops_of_ev {A : presentation.Free} {f : A ⟶ point}
    (h : HasNoLoops twists (tensorHom (𝟙 point) f ≫ evHom)) : HasNoLoops twists f := by
  have := pointDualData.isEquivalence_evFunctor A
  exact h.of_injective (fun θ => (pointDualData.evFunctor A).map θ)
    (fun θ θ' e => (pointDualData.evFunctor A).map_injective e)
    ((pointDualData.evFunctor A).map_id _)
    (fun θ hθ => ((IsPastingOf.id _).tensor hθ).whiskerRight _)

/-- The point has no loops. -/
theorem hasNoLoops_point : HasNoLoops twists (𝟙 point) :=
  hasNoLoops_of_ev (HasNoLoops.of_iso (g := evHom)
    (fun _ hθ => eq_id_of_isPastingOf_ev hθ)
    (((isPastingIso_cohIso (.tensorId point.word point.word)).symm.whiskerRight evHom).trans
      (isPastingIso_cohIso (.idComp _))))

/-- The second pairing of three points has no loops. -/
theorem hasNoLoops_fold : HasNoLoops twists fold := by
  refine hasNoLoops_of_ev (HasNoLoops.of_cls ?_ classOf_id_fold_ev)
  let k := tensorHom (𝟙 point)
      (SymmetricMonoidalBicategoryData.associator point point point).hom ≫
    (SymmetricMonoidalBicategoryData.associator point point pair).inv
  let k' := (SymmetricMonoidalBicategoryData.associator point point pair).hom ≫
    tensorHom (𝟙 point) (SymmetricMonoidalBicategoryData.associator point point point).inv
  have e₁ : classOf twists (k ≫ k') =
      classOf twists (𝟙 (tensorObj point (tensorObj pair point))) := by
    change (MonoidalCategoryStruct.whiskerLeft letter
        (MonoidalCategoryStruct.associator letter letter letter).hom ≫
      (MonoidalCategoryStruct.associator _ _ _).inv) ≫
      (MonoidalCategoryStruct.associator _ _ _).hom ≫ MonoidalCategoryStruct.whiskerLeft letter
        (MonoidalCategoryStruct.associator letter letter letter).inv = _
    simp
    rfl
  have e₂ : classOf twists (k' ≫ k) = classOf twists (𝟙 (tensorObj pair pair)) := by
    change ((MonoidalCategoryStruct.associator _ _ _).hom ≫ MonoidalCategoryStruct.whiskerLeft
        letter (MonoidalCategoryStruct.associator letter letter letter).inv) ≫
      MonoidalCategoryStruct.whiskerLeft letter
        (MonoidalCategoryStruct.associator letter letter letter).hom ≫
      (MonoidalCategoryStruct.associator _ _ _).inv = _
    simp
    rfl
  obtain ⟨i, -⟩ := exists_isPastingIso_of_cls e₁
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls e₂
  exact hasNoLoops_separate.comp_left i hj

/-- The first pairing of three points has no loops. -/
theorem hasNoLoops_foldLeft : HasNoLoops twists (ElbowCells.foldLeft (a := point) evHom) := by
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls classOf_outerExchange_twice
  refine HasNoLoops.of_cls (hasNoLoops_fold.comp_left j hj) ?_
  exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) classOf_outerExchange_twice.symm).trans
    ((show (classOf twists outerExchange ≫ classOf twists outerExchange) ≫
        classOf twists (ElbowCells.foldLeft (a := point) evHom) =
      classOf twists (outerExchange ≫ fold) from
      (Category.assoc _ _ _).trans
        (congrArg (classOf twists outerExchange ≫ ·) classOf_outerExchange_foldLeft))))

/-- The outer pairing of three points has no loops. -/
theorem hasNoLoops_turnedFold : HasNoLoops twists (turnFirst ≫ fold) := by
  obtain ⟨j, hj⟩ := exists_isPastingIso_of_cls classOf_turnFirst_twice
  exact hasNoLoops_fold.comp_left j hj

/-- The coevaluation has no loops. -/
theorem hasNoLoops_coev : HasNoLoops twists coevHom := fun θ hθ => by
  have hu : (genCell .cup : 𝟙 (unit : presentation.Free) ⟶ circle) ≫ circleTwist = genCell .cup :=
    @IsMonHom.one_hom ((unit : presentation.Free) ⟶ unit) _ _ circle circle circleMonObj
      circleMonObj circleTwist isMonHom_circleTwist
  obtain ⟨_, σ, τ, hσ, hτ, e⟩ := exists_isShuffle_twists (n := 1) (k := 1)
    (((isPastingIso_cohIso (.idComp circle)).hom.comp (hθ.whiskerRight evHom)).comp
      (isPastingIso_cohIso (.idComp circle)).inv)
  rw [isShuffle_eq_refl hσ le_rfl, Iso.refl_hom, Category.id_comp, eqToHom_refl,
    Category.comp_id] at e
  have e' : θ ▷ evHom = (λ_ circle).inv ≫ τ ≫ (λ_ circle).hom :=
    (eq_conj_self (λ_ circle) (θ ▷ evHom)).trans
      (congrArg (fun x => (λ_ circle).inv ≫ x ≫ (λ_ circle).hom) e)
  refine eq_of_whiskerRight_eq presentedCoevAdjunction ?_
  refine ((congrArg (presentedCoevAdjunction.unit ≫ ·) e').trans ?_).trans
    ((congrArg (presentedCoevAdjunction.unit ≫ ·) (id_whiskerRight coevHom evHom)).trans
      (Category.comp_id _)).symm
  cases hτ with
  | keep h =>
    cases h
    exact (congrArg (fun x => _ ≫ (λ_ circle).inv ≫ x ≫ _) (id_whiskerRight _ _)).trans (by simp)
  | twist h =>
    cases h
    exact (congrArg (fun x => _ ≫ (λ_ circle).inv ≫ x ≫ _)
      ((congrArg (· ≫ _) (id_whiskerRight _ _)).trans (Category.id_comp _))).trans
        ((congrArg (_ ≫ ·) (leftUnitor_conj_eq circleTwist)).trans hu)

end Loops

end Canon.Bord2.Unoriented
