import Canon.Other.Proofs.Lemmas.TQFT.Extended.Faithfulness.Unoriented.FlipCells

/-!
# The crosscap of the unoriented presentation

A saddle on two strands, turned and closed up with the arc beside it, is a 2-morphism from a point
to itself up to cusps. Closed by the elbows it goes from a circle to a circle, and by a Morse
relation it is the crosscap, a 2-morphism from nothing to a circle, merged with the circle.

## Main definitions

* `Bord2.Unoriented.turnedPiece`, `Bord2.Unoriented.crosscap`.
* `Bord2.Unoriented.IsCircleCell`: cup, cap, two saddles between elbows and the crosscap.

## Main results

* `Bord2.Unoriented.isClosedPasting_turnedPiece`: the closed turned saddle is generated.
-/

namespace Canon.Bord2.Unoriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free ClassCategory

/-- A pair inserted behind the point. -/
abbrev insertPair : point ⟶ tensorObj (tensorObj point point) point :=
  (SymmetricMonoidalBicategoryData.rightUnitor point).hom ≫ tensorHom (𝟙 point) coevHom ≫
    (SymmetricMonoidalBicategoryData.associator point point point).inv

/-- The evaluation on the last two of three points. -/
abbrev fold : tensorObj (tensorObj point point) point ⟶ point :=
  ElbowCells.foldRight (b := point) evHom

/-- The separating saddle, turned and folded behind an inserted pair. -/
abbrev turnedPiece :
    insertPair ≫ tensorHom ((evHom ≫ coevHom) ≫ braiding point point) (𝟙 point) ≫ fold ⟶
      insertPair ≫ tensorHom (𝟙 pair ≫ braiding point point) (𝟙 point) ≫ fold :=
  insertPair ◁
    (tensorHom₂ ((genCell .saddle : evHom ≫ coevHom ⟶ 𝟙 pair) ▷ braiding point point)
      (𝟙 (𝟙 point)) ▷ fold)

/-- Both ends of the turned piece, beside a point and evaluated, are the evaluation. -/
theorem classOf_turnedPiece_ends :
    classOf twists (tensorHom (insertPair ≫
      tensorHom ((evHom ≫ coevHom) ≫ braiding point point) (𝟙 point) ≫ fold) (𝟙 point) ≫ evHom) =
        classOf twists evHom ∧
    classOf twists (tensorHom (insertPair ≫
      tensorHom (𝟙 pair ≫ braiding point point) (𝟙 point) ≫ fold) (𝟙 point) ≫ evHom) =
        classOf twists evHom := by
  refine ⟨?_, ?_⟩
  · change MonoidalCategoryStruct.whiskerRight
      (classOf twists (insertPair ≫
        tensorHom ((evHom ≫ coevHom) ≫ braiding point point) (𝟙 point) ≫ fold)) letter ≫ evClass = _
    rw [show classOf twists (insertPair ≫
        tensorHom ((evHom ≫ coevHom) ≫ braiding point point) (𝟙 point) ≫ fold) = 𝟙 letter from
      isZigzag_classes.insert_elbows_fold turn_classes.2]
    exact (congrArg (· ≫ evClass) (MonoidalCategory.id_whiskerRight _ _)).trans
      (Category.id_comp _)
  · change MonoidalCategoryStruct.whiskerRight
      (classOf twists (insertPair ≫
        tensorHom (𝟙 pair ≫ braiding point point) (𝟙 point) ≫ fold)) letter ≫ evClass = _
    rw [show classOf twists (insertPair ≫
        tensorHom (𝟙 pair ≫ braiding point point) (𝟙 point) ≫ fold) = 𝟙 letter from
      isZigzag_classes.insert_turn_fold turn_classes.1 turn_classes.2]
    exact (congrArg (· ≫ evClass) (MonoidalCategory.id_whiskerRight _ _)).trans
      (Category.id_comp _)

/-- A pasting from the evaluation beside the source of the turned piece to the evaluation. -/
noncomputable def sourceIso : tensorHom (insertPair ≫
    tensorHom ((evHom ≫ coevHom) ≫ braiding point point) (𝟙 point) ≫ fold) (𝟙 point) ≫ evHom ≅
      evHom :=
  (exists_isPastingIso_of_cls classOf_turnedPiece_ends.1).choose

/-- A pasting from the evaluation beside the target of the turned piece to the evaluation. -/
noncomputable def targetIso : tensorHom (insertPair ≫
    tensorHom (𝟙 pair ≫ braiding point point) (𝟙 point) ≫ fold) (𝟙 point) ≫ evHom ≅ evHom :=
  (exists_isPastingIso_of_cls classOf_turnedPiece_ends.2).choose

/-- The turned saddle as a 2-morphism of the evaluation. -/
noncomputable def turnedSaddle : evHom ⟶ evHom :=
  sourceIso.inv ≫ tensorHom₂ turnedPiece (𝟙 (𝟙 point)) ▷ evHom ≫ targetIso.hom

/-- The crosscap: a circle is born and the turned saddle acts on it. -/
noncomputable def crosscap : 𝟙 (unit : presentation.Free) ⟶ coevHom ≫ evHom :=
  genCell .cup ≫ coevHom ◁ turnedSaddle

/-- The birth and death of a circle, the saddles between two elbows and the crosscap. -/
inductive IsCircleCell : ∀ ⦃f g : (unit : presentation.Free) ⟶ unit⦄, (f ⟶ g) → Prop
  /-- A circle is born. -/
  | cup : IsCircleCell (f := 𝟙 unit) (g := coevHom ≫ evHom) (genCell .cup)
  /-- A circle dies. -/
  | cap : IsCircleCell (f := coevHom ≫ evHom) (g := 𝟙 unit) (genCell .cap)
  /-- Two circles merge. -/
  | merge : IsCircleCell (coevHom ◁
      ((genCell .saddle : evHom ≫ coevHom ⟶ 𝟙 pair) ▷ evHom))
  /-- A circle splits. -/
  | split : IsCircleCell (coevHom ◁
      ((genCell .saddle' : 𝟙 pair ⟶ evHom ≫ coevHom) ▷ evHom))
  /-- A crosscap is born. -/
  | crosscap : IsCircleCell crosscap

/-- A composite behind the coevaluation is generated if both parts are. -/
theorem isClosedPasting_whiskerLeft_comp {f g h : pair ⟶ (unit : presentation.Free)} {η : f ⟶ g}
    {θ : g ⟶ h} (hη : IsClosedPasting twists IsCircleCell (coevHom ◁ η))
    (hθ : IsClosedPasting twists IsCircleCell (coevHom ◁ θ)) :
    IsClosedPasting twists IsCircleCell (coevHom ◁ (η ≫ θ)) :=
  Bicategory.whiskerLeft_comp coevHom η θ ▸ hη.comp hθ

/-- Conjugating back gives the morphism. -/
theorem eq_conj_conj {C : Type*} [Category C] {X Y X' Y' : C} (i : X ≅ X') (j : Y ≅ Y')
    (f : X ⟶ Y) : i.hom ≫ (i.inv ≫ f ≫ j.hom) ≫ j.inv = f := by
  simp

/-- A 2-morphism of `e` is a unit and a counit around its composite with a right adjoint. -/
theorem eq_unit_counit {B : Type*} [Bicategory B] {a b : B} {e : a ⟶ b} {c : b ⟶ a}
    (u : 𝟙 b ⟶ c ≫ e) (s : e ≫ c ⟶ 𝟙 a)
    (h : (ρ_ e).inv ≫ e ◁ u ⊗≫ s ▷ e ≫ (λ_ e).hom = 𝟙 e) (τ : e ⟶ e) :
    τ = (ρ_ e).inv ≫ e ◁ (u ≫ c ◁ τ) ≫ (α_ e c e).inv ≫ s ▷ e ≫ (λ_ e).hom := by
  conv_lhs => rw [← Category.id_comp τ, ← h]
  simp only [bicategoricalComp, BicategoricalCoherence.iso, Category.assoc,
    Bicategory.whiskerLeft_comp]
  rw [← leftUnitor_naturality, ← whisker_exchange_assoc]
  simp

/-- The turned saddle is a crosscap and a saddle. -/
theorem turnedSaddle_eq :
    turnedSaddle = (ρ_ evHom).inv ≫ evHom ◁ crosscap ≫ (α_ _ _ _).inv ≫
      (genCell .saddle : evHom ≫ coevHom ⟶ 𝟙 pair) ▷ evHom ≫ (λ_ evHom).hom :=
  have h : presentedCells.cupSaddleEv = 𝟙 evHom := presented_eq (.morse .cupSaddleEv)
  eq_unit_counit (genCell .cup) (genCell .saddle : evHom ≫ coevHom ⟶ 𝟙 pair)
    h
    turnedSaddle

/-- The closed turned saddle is merged from a crosscap. -/
theorem isClosedPasting_turnedPiece :
    IsClosedPasting twists IsCircleCell
      (coevHom ◁ (tensorHom₂ turnedPiece (𝟙 (𝟙 point)) ▷ evHom)) := by
  have e : tensorHom₂ turnedPiece (𝟙 (𝟙 point)) ▷ evHom =
      sourceIso.hom ≫ turnedSaddle ≫ targetIso.inv := by
    rw [turnedSaddle]
    exact (eq_conj_conj _ _ _).symm
  have hs := (exists_isPastingIso_of_cls classOf_turnedPiece_ends.1).choose_spec
  have ht := (exists_isPastingIso_of_cls classOf_turnedPiece_ends.2).choose_spec
  rw [e, turnedSaddle_eq]
  refine isClosedPasting_whiskerLeft_comp (.pasting (hs.hom.whiskerLeft _)) ?_
  refine isClosedPasting_whiskerLeft_comp ?_ (.pasting (ht.inv.whiskerLeft _))
  refine isClosedPasting_whiskerLeft_comp
    (.pasting ((isPastingIso_cohIso (.compId _)).inv.whiskerLeft _)) ?_
  refine isClosedPasting_whiskerLeft_comp
    (IsClosedPasting.of_isConjugate (IsConjugate.comp_whiskerLeft _ _ _).symm
      ((IsClosedPasting.of IsCircleCell.crosscap).whiskerLeft _)) ?_
  refine isClosedPasting_whiskerLeft_comp
    (.pasting ((isPastingIso_cohIso (.compAssoc _ _ _)).hom.whiskerLeft _)) ?_
  refine isClosedPasting_whiskerLeft_comp (.of .merge) ?_
  exact .pasting ((isPastingIso_cohIso (.idComp _)).hom.whiskerLeft _)

end Canon.Bord2.Unoriented
