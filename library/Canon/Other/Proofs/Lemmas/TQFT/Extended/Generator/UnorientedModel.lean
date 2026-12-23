import Canon.Other.Proofs.Lemmas.Category.Bicategory.TwistedAdjunction
import Canon.Other.Proofs.Lemmas.TQFT.Extended.CoevaluationFlips
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.OrientedModel
import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.Twists
import Canon.Other.Proofs.Lemmas.TQFT.Extended.UnorientedCells

/-!
# The unoriented model of the point and elbows

With one sign of points, the point, the elbows, the saddles, the birth and death of a circle, the
cusp and the twists of the elbows are a model of the presentation of unoriented 2-dimensional
bordisms.

## Main definitions

* `Bord2.Unoriented.pointModel`: the model.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bord2.Unoriented

open SymmetricMonoidalBicategoryData SymmetricMonoidalComputad SymmetricMonoidalPresentation
  SymmetricMonoidalPresentation.Free

/-- The point without orientation. -/
abbrev bordismPoint : BordismPoints PUnit.{1} := BordismPoints.point PUnit.unit

/-- The evaluation of the point without orientation. -/
abbrev evPoint : tensorObj bordismPoint bordismPoint ⟶ (unit : BordismPoints PUnit.{1}) :=
  evHom PUnit.unit

/-- The coevaluation of the point without orientation. -/
abbrev coevPoint : (unit : BordismPoints PUnit.{1}) ⟶ tensorObj bordismPoint bordismPoint :=
  coevHom PUnit.unit

theorem isArcs_zigzagPoint : MooreBordism.IsArcs (zigzagFst evPoint coevPoint) :=
  MooreBordism.isArcs_zigzagFst (a := bordismPoint) (b := bordismPoint) _ _ (isArcs_evaluation _)
    (isArcs_coevaluation _) Set.subsingleton_singleton

/-- The cusp of the point without orientation. -/
def pointCusp : zigzagFst evPoint coevPoint ≅ 𝟙 bordismPoint :=
  cuspIso Set.subsingleton_singleton isArcs_zigzagPoint

theorem exists_evTwist :
    ∃ e : evPoint ≅ braiding bordismPoint bordismPoint ≫ evPoint, TwoCell.IsSweep e.hom :=
  MooreBordism.exists_iso_of_ends (isArcs_evaluation _) ((isArcs_evaluation _).arcs_comp _)
    (z₀ := .inl (pointTags.left.toFun 0))
    (z₁ := .inl (pointTags.right.toFun 0)) fun z hz ↦ by
      rcases z with x | x
      · rcases hz with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        exacts [Or.inl rfl, Or.inr rfl]
      · exact hz.elim

theorem exists_coevTwist :
    ∃ e : coevPoint ≅ coevPoint ≫ braiding bordismPoint bordismPoint, TwoCell.IsSweep e.hom :=
  MooreBordism.exists_iso_of_ends (isArcs_coevaluation _) ((isArcs_coevaluation _).comp_arcs _)
    (z₀ := .inr (pointTags.left.toFun 0))
    (z₁ := .inr (pointTags.right.toFun 0)) fun z hz ↦ by
      rcases z with x | x
      · exact hz.elim
      · rcases hz with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        exacts [Or.inl rfl, Or.inr rfl]

/-- The values of the elbows. -/
def elbowValue : ∀ {a b : Word Unit}, Elbow a b →
    (a.eval (fun _ ↦ bordismPoint) ⟶ b.eval (fun _ ↦ bordismPoint))
  | _, _, .ev => evPoint
  | _, _, .coev => coevPoint

/-- The values of the generators. -/
@[reducible]
def pointInterpretation : Unoriented.computad.Interpretation (BordismPoints PUnit.{1}) where
  obj _ := bordismPoint
  hom := elbowValue
  hom₂ η := match η with
    | .cup => circleBirth PUnit.unit
    | .cap => circleDeath PUnit.unit
    | .saddle => (saddlePair PUnit.unit).hom
    | .saddle' => (saddlePair PUnit.unit).inv
    | .cuspDeath => pointCusp.hom
    | .cuspBirth => pointCusp.inv
    | .evUntwist => exists_evTwist.choose.inv
    | .evTwist => exists_evTwist.choose.hom
    | .coevUntwist => exists_coevTwist.choose.inv
    | .coevTwist => exists_coevTwist.choose.hom

theorem isSweep_twists :
    (TwoCell.IsSweep exists_evTwist.choose.hom ∧ TwoCell.IsSweep exists_evTwist.choose.inv) ∧
      TwoCell.IsSweep exists_coevTwist.choose.hom ∧
      TwoCell.IsSweep exists_coevTwist.choose.inv :=
  ⟨⟨exists_evTwist.choose_spec, @TwoCell.isSweep_inv _ _ _ _ _ _ _ exists_evTwist.choose_spec⟩,
    exists_coevTwist.choose_spec, @TwoCell.isSweep_inv _ _ _ _ _ _ _ exists_coevTwist.choose_spec⟩

/-- The elbow cells of the point without orientation. -/
abbrev pointCells : ElbowCells bordismPoint bordismPoint evPoint coevPoint evPoint coevPoint :=
  cellsOf pointInterpretation

/-- The saddles of the point are their own turns. -/
theorem isTurn_pointSaddle :
    IsTurn (saddlePair PUnit.unit :
      CellPair (evPoint ≫ coevPoint) (𝟙 (tensorObj bordismPoint bordismPoint)))
      (saddlePair PUnit.unit) :=
  have h := isSaddle_saddlePair (PUnit.unit : PUnit.{1})
  have h' := isSaddle_saddleTurn (PUnit.unit : PUnit.{1})
  have k := isTurn_saddleTurn (saddlePair (PUnit.unit : PUnit.{1}))
  ⟨h.1.trans (h'.1.symm.trans k.1), h.2.trans (h'.2.symm.trans k.2)⟩

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 4000000 in
-- The reflected cusp is a long pasting, which has to be seen to be a sweep.
theorem isSweep_cuspReflected {ε : Type} [InvolutiveNeg ε]
    (J : Unoriented.computad.Interpretation (BordismPoints ε))
    (h₁ : TwoCell.IsSweep (J.hom₂ Cell.evTwist)) (h₂ : TwoCell.IsSweep (J.hom₂ Cell.evUntwist))
    (h₃ : TwoCell.IsSweep (J.hom₂ Cell.coevTwist)) (h₄ : TwoCell.IsSweep (J.hom₂ Cell.coevUntwist))
    (h₅ : TwoCell.IsSweep (J.hom₂ Cell.cuspDeath))
    (h₆ : TwoCell.IsSweep (J.hom₂ Cell.cuspBirth)) :
    TwoCell.IsSweep (reflectedOf J).hom ∧ TwoCell.IsSweep (reflectedOf J).inv :=
  ⟨inferInstance, inferInstance⟩

/-- A sweep applied twice, the second time past a bordism, is a sweep. -/
theorem isSweep_twice {A U : BordismPoints PUnit.{1}} {e : A ⟶ U} {c : U ⟶ A} {b : A ⟶ A}
    (η : e ⟶ b ≫ e) (θ : c ⟶ c ≫ b) (hη : TwoCell.IsSweep η) (hθ : TwoCell.IsSweep θ) :
    TwoCell.IsSweep (η ≫ b ◁ η) ∧ TwoCell.IsSweep (θ ≫ θ ▷ b) :=
  ⟨inferInstance, inferInstance⟩

/-- Elbows braided twice are swept to the elbows. -/
theorem isSweep_braidTwice {A B : BordismPoints PUnit.{1}} (e : tensorObj A B ⟶ unit)
    (c : unit ⟶ tensorObj A B) :
    TwoCell.IsSweep (evBraidTwice e).hom ∧ TwoCell.IsSweep (coevBraidTwice c).hom :=
  ⟨inferInstance, inferInstance⟩

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- Twists twice are the syllepsis, and neither cap nor cup sees which elbow was twisted. -/
theorem twist_relations :
    exists_evTwist.choose.hom ≫ braiding bordismPoint bordismPoint ◁ exists_evTwist.choose.hom =
        (evBraidTwice evPoint).hom ∧
      exists_coevTwist.choose.hom ≫
        exists_coevTwist.choose.hom ▷ braiding bordismPoint bordismPoint =
        (coevBraidTwice coevPoint).hom ∧
      coevPoint ◁ exists_evTwist.choose.inv ≫ circleDeath PUnit.unit =
        (α_ coevPoint (braiding bordismPoint bordismPoint) evPoint).inv ≫
          exists_coevTwist.choose.inv ▷ evPoint ≫ circleDeath PUnit.unit ∧
      circleBirth PUnit.unit ≫ coevPoint ◁ exists_evTwist.choose.hom =
        circleBirth PUnit.unit ≫ exists_coevTwist.choose.hom ▷ evPoint ≫
          (α_ coevPoint (braiding bordismPoint bordismPoint) evPoint).hom := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := isSweep_twists
  obtain ⟨q₁, q₂⟩ := isSweep_twice exists_evTwist.choose.hom exists_coevTwist.choose.hom h₁ h₃
  obtain ⟨t₁, t₂⟩ := isSweep_braidTwice evPoint coevPoint
  refine ⟨TwoCell.eq_of_isSweep (h := q₁) (h' := t₁)
      (((isArcs_evaluation _).arcs_comp _).arcs_comp _) _ _,
    TwoCell.eq_of_isSweep (h := q₂) (h' := t₂)
      (((isArcs_coevaluation _).comp_arcs _).comp_arcs _) _ _, ?_, ?_⟩
  case refine_2 =>
    refine BicatTwist.unit_twist_of_slide (b := braiding bordismPoint bordismPoint)
        (saddlePair PUnit.unit).hom
      (circleBirth PUnit.unit) exists_evTwist.choose.hom exists_coevTwist.choose.hom
      (cupSaddle_eq_id PUnit.unit pointCells rfl rfl)
      (cupSaddleEv_eq_id PUnit.unit pointCells rfl rfl)
      (TwoCell.IsConj.eq ?_ ((isArcs_evaluation _).comp (isArcs_coevaluation _) fun _ hy ↦ hy.elim)
        (MooreBordism.isArcs_arcs _))
    exact ((isConj_coherentComp_left _ _).trans (TwoCell.isConj_comp_right _ _)).trans
      (isTurn_pointSaddle.isConj_past_hom.trans
        ((isConj_coherentComp_left _ _).trans (TwoCell.isConj_comp_right _ _)).symm)
  refine cap_twist (b := braiding bordismPoint bordismPoint) (saddlePair PUnit.unit).inv
    (circleDeath PUnit.unit)
    exists_evTwist.choose.inv exists_coevTwist.choose.inv
    (saddleCap_eq_id PUnit.unit pointCells rfl rfl)
    (saddleCapEv_eq_id PUnit.unit pointCells rfl rfl)
    (TwoCell.IsConj.eq ?_ (MooreBordism.isArcs_arcs _)
      ((isArcs_evaluation _).comp (isArcs_coevaluation _) fun _ hy ↦ hy.elim))
  exact ((TwoCell.isConj_comp_left _ _).trans (isConj_coherentComp_right _ _)).trans
    (isTurn_pointSaddle.isConj_past.trans
      ((TwoCell.isConj_comp_left _ _).trans (isConj_coherentComp_right _ _)).symm)

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- Every relation holds for the point and elbows. -/
theorem pointInterpretation_relation {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g}
    (h : Relation η θ) :
    evalCell (freeModel pointInterpretation) η = evalCell (freeModel pointInterpretation) θ := by
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := isSweep_twists
  have h₅ : TwoCell.IsSweep pointCusp.hom := isSweep_cuspIso _ _
  have h₆ : TwoCell.IsSweep pointCusp.inv := @TwoCell.isSweep_inv _ _ _ _ _ _ _ h₅
  obtain ⟨r₁, r₂⟩ := isSweep_cuspReflected pointInterpretation h₁ h₂ h₃ h₄ h₅ h₆
  have : TwoCell.IsSweep pointCells.cuspFst.hom := h₅
  have : TwoCell.IsSweep pointCells.cuspFst.inv := h₆
  have : TwoCell.IsSweep pointCells.cuspSnd.hom := r₁
  have : TwoCell.IsSweep pointCells.cuspSnd.inv := r₂
  have : TwoCell.IsSweep pointCells.cuspFst'.hom := r₁
  have : TwoCell.IsSweep pointCells.cuspFst'.inv := r₂
  have hF := cuspFlip_eq (a := (PUnit.unit : PUnit.{1})) rfl pointCells
    (isSaddle_saddlePair _) isTurn_pointSaddle (isArcs_evaluation _) (isArcs_evaluation _)
  have hS := swallowtail_eq_id pointCells (isArcs_coevaluation _) (isArcs_evaluation _)
  have hFlip := fun {x y : BordismPoints PUnit.{1}} {k l : x ⟶ y} {η θ : k ⟶ l}
      (h : pointCells.CuspFlip η θ) ↦
    pointCells.cuspFlip_eq_of_folds
      (fun h ↦ by
        cases h
        · exact cupSaddle_eq_id PUnit.unit pointCells rfl rfl
        · exact cupSaddleEv_eq_id PUnit.unit pointCells rfl rfl
        · exact saddleCap_eq_id PUnit.unit pointCells rfl rfl
        · exact saddleCapEv_eq_id PUnit.unit pointCells rfl rfl
        · exact cupSaddle_eq_id PUnit.unit pointCells rfl rfl
        · exact cupSaddleEv_eq_id PUnit.unit pointCells rfl rfl
        · exact saddleCap_eq_id PUnit.unit pointCells rfl rfl
        · exact saddleCapEv_eq_id PUnit.unit pointCells rfl rfl)
      pointCusp.hom_inv_id (TwoCell.eq_of_isSweep (MooreBordism.isArcs_id _) _ _)
      (TwoCell.eq_of_isSweep (MooreBordism.isArcs_zigzagSnd (a := bordismPoint)
        (b := bordismPoint) _ _ (isArcs_evaluation _) (isArcs_coevaluation _)
        Set.subsingleton_singleton) _ _)
      pointCusp.inv_hom_id hF.1 hF.2 hF.1 hF.2 h
  cases h with
  | morse h =>
    cases h
    · exact cupSaddle_eq_id PUnit.unit pointCells rfl rfl
    · exact cupSaddleEv_eq_id PUnit.unit pointCells rfl rfl
    · exact saddleCap_eq_id PUnit.unit pointCells rfl rfl
    · exact saddleCapEv_eq_id PUnit.unit pointCells rfl rfl
    · exact cupSaddle_eq_id PUnit.unit pointCells rfl rfl
    · exact cupSaddleEv_eq_id PUnit.unit pointCells rfl rfl
    · exact saddleCap_eq_id PUnit.unit pointCells rfl rfl
    · exact saddleCapEv_eq_id PUnit.unit pointCells rfl rfl
  | cuspInversion => exact pointCusp.hom_inv_id
  | cuspInversion' => exact pointCusp.inv_hom_id
  | swallowtail => exact (eval_swallowtail pointInterpretation).trans hS.1
  | swallowtailEv => exact (eval_swallowtailEv pointInterpretation).trans hS.2.2.1
  | cuspFlip h =>
    cases h
    · exact (eval_flipCuspSaddle pointInterpretation).trans
        (hF.1.trans (eval_flipSaddleCusp pointInterpretation).symm)
    · exact (eval_flipCuspSaddleRev pointInterpretation).trans
        (hF.2.trans (eval_flipSaddleCuspRev pointInterpretation).symm)
    · exact (eval_flipCuspSaddle pointInterpretation).trans
        (hF.1.trans (eval_flipSaddleCusp pointInterpretation).symm)
    · exact (eval_flipCuspSaddleRev pointInterpretation).trans
        (hF.2.trans (eval_flipSaddleCuspRev pointInterpretation).symm)
    · exact (eval_flipCoevCuspSaddle pointInterpretation).trans
        ((hFlip .flipCoev).trans (eval_flipCoevSaddleCusp pointInterpretation).symm)
    · exact (eval_flipCoevCuspSaddleRev pointInterpretation).trans
        ((hFlip .flipCoevRev).trans (eval_flipCoevSaddleCuspRev pointInterpretation).symm)
    · exact (eval_flipCoevCuspSaddle pointInterpretation).trans
        ((hFlip .flipCoev).trans (eval_flipCoevSaddleCusp pointInterpretation).symm)
    · exact (eval_flipCoevCuspSaddleRev pointInterpretation).trans
        ((hFlip .flipCoevRev).trans (eval_flipCoevSaddleCuspRev pointInterpretation).symm)
  | evTwistUntwist => exact exists_evTwist.choose.hom_inv_id
  | evUntwistTwist => exact exists_evTwist.choose.inv_hom_id
  | coevTwistUntwist => exact exists_coevTwist.choose.hom_inv_id
  | coevUntwistTwist => exact exists_coevTwist.choose.inv_hom_id
  | evTwistTwice => exact twist_relations.1
  | coevTwistTwice => exact twist_relations.2.1
  | symmetryCap => exact twist_relations.2.2.1
  | symmetryCup => exact twist_relations.2.2.2

/-- The point and elbows as a model of the presentation of unoriented 2-dimensional bordisms. -/
def pointModel : Unoriented.presentation.Model (BordismPoints PUnit.{1}) where
  toInterpretation := pointInterpretation
  rel h := pointInterpretation_relation h

end Canon.Bord2.Unoriented
