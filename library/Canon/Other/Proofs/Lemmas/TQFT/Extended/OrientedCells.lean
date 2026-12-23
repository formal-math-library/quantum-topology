import Canon.Other.Proofs.Lemmas.TQFT.Extended.CoevaluationFlips
import Canon.Other.Proofs.Lemmas.TQFT.Extended.TurnedMorse
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Relations
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.UniversalModel
import Canon.Other.Proofs.TQFT.Extended.Presentation.Oriented

/-!
# Models of the oriented presentation as coherent cell data

A model of the oriented presentation is the same as two objects with two elbows, eight cells and
sixteen equations between the composites of `Canon.Bord2.ElbowCells`, from which the remaining
cusp flips follow.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

section Data

universe w v u

/-- Values of the generators of the oriented presentation. -/
structure CellData (M : Type u) [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] where
  /-- The value of the positive point. -/
  plus : M
  /-- The value of the negative point. -/
  minus : M
  /-- The value of the evaluation. -/
  ev : tensorObj plus minus ⟶ unit
  /-- The value of the coevaluation. -/
  coev : unit ⟶ tensorObj plus minus
  /-- The saddles. -/
  saddle : CellPair (ev ≫ coev) (𝟙 (tensorObj plus minus))
  /-- The birth of a circle. -/
  cup : 𝟙 unit ⟶ coev ≫ ev
  /-- The death of a circle. -/
  cap : coev ≫ ev ⟶ 𝟙 unit
  /-- The cusps of the positive point. -/
  cuspPlus : CellPair (zigzagFst ev (coev ≫ braiding plus minus)) (𝟙 plus)
  /-- The cusps of the negative point. -/
  cuspMinus : CellPair (zigzagSnd ev (coev ≫ braiding plus minus)) (𝟙 minus)

namespace CellData

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M] (D : CellData M)

/-- The elbow cells of both orders of the ends. -/
abbrev elbowCells : ElbowCells D.plus D.minus D.ev D.coev (braiding D.minus D.plus ≫ D.ev)
    (D.coev ≫ braiding D.plus D.minus) :=
  ElbowCells.ofFirst D.saddle D.cup D.cap D.cuspPlus D.cuspMinus

/-- The elbow cells with the negative point first. -/
abbrev turnedCells : ElbowCells D.minus D.plus (braiding D.minus D.plus ≫ D.ev)
    (D.coev ≫ braiding D.plus D.minus) D.ev D.coev :=
  D.elbowCells.turn

/-- The relations of the oriented presentation, with the cusp flips on three strands to one only:
the others follow from these. -/
structure IsCoherent : Prop where
  /-- A cup and a saddle cancel on the coevaluation. -/
  cupSaddle : D.elbowCells.cupSaddle = 𝟙 D.coev
  /-- A cup and a saddle cancel on the evaluation. -/
  cupSaddleEv : D.elbowCells.cupSaddleEv = 𝟙 D.ev
  /-- A saddle and a cap cancel on the coevaluation. -/
  saddleCap : D.elbowCells.saddleCap = 𝟙 D.coev
  /-- A saddle and a cap cancel on the evaluation. -/
  saddleCapEv : D.elbowCells.saddleCapEv = 𝟙 D.ev
  /-- The swallowtail on the coevaluation. -/
  swallowtail : D.elbowCells.swallowtail = 𝟙 _
  /-- The swallowtail on the coevaluation, permuted. -/
  swallowtailRev : D.elbowCells.swallowtailRev = 𝟙 _
  /-- The swallowtail on the evaluation. -/
  swallowtailEv : D.elbowCells.swallowtailEv = 𝟙 D.ev
  /-- The swallowtail on the evaluation, permuted. -/
  swallowtailEvRev : D.elbowCells.swallowtailEvRev = 𝟙 D.ev
  /-- The cusp flip at the positive point. -/
  cuspFlipPlus : D.elbowCells.flipCuspSaddle = D.elbowCells.flipSaddleCusp
  /-- The cusp flip at the positive point, permuted. -/
  cuspFlipPlusRev : D.elbowCells.flipCuspSaddleRev = D.elbowCells.flipSaddleCuspRev
  /-- The cusp flip at the negative point. -/
  cuspFlipMinus : D.turnedCells.flipCuspSaddle = D.turnedCells.flipSaddleCusp
  /-- The cusp flip at the negative point, permuted. -/
  cuspFlipMinusRev : D.turnedCells.flipCuspSaddleRev = D.turnedCells.flipSaddleCuspRev
  /-- The cusps of the positive point are inverse. -/
  cuspPlus_hom_inv : D.cuspPlus.hom ≫ D.cuspPlus.inv = 𝟙 _
  /-- The cusps of the positive point are inverse. -/
  cuspPlus_inv_hom : D.cuspPlus.inv ≫ D.cuspPlus.hom = 𝟙 _
  /-- The cusps of the negative point are inverse. -/
  cuspMinus_hom_inv : D.cuspMinus.hom ≫ D.cuspMinus.inv = 𝟙 _
  /-- The cusps of the negative point are inverse. -/
  cuspMinus_inv_hom : D.cuspMinus.inv ≫ D.cuspMinus.hom = 𝟙 _

/-- The values of the points. -/
@[reducible]
def obj : Point → M
  | .plus => D.plus
  | .minus => D.minus

/-- The values of the elbows. -/
@[reducible]
def hom : ∀ {a b : Word Point}, Elbow a b → (a.eval D.obj ⟶ b.eval D.obj)
  | _, _, .ev => D.ev
  | _, _, .coev => D.coev

/-- Cell data as an interpretation of the computad. -/
@[reducible]
def interpretation : computad.Interpretation M where
  obj := D.obj
  hom := D.hom
  hom₂ η := match η with
    | .circleBirth => D.cup
    | .circleDeath => D.cap
    | .saddle => D.saddle.hom
    | .saddle' => D.saddle.inv
    | .cuspPlusDeath => D.cuspPlus.hom
    | .cuspPlusBirth => D.cuspPlus.inv
    | .cuspMinusDeath => D.cuspMinus.hom
    | .cuspMinusBirth => D.cuspMinus.inv

end CellData

end Data

universe w₁ v₁ u₁

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] [SymmetricMonoidalBicategory M]

/-- An interpretation of the computad, as a model of the free presentation. -/
abbrev freeModel (I : computad.Interpretation M) : computad.freePresentation.Model M :=
  ⟨I, fun h => h.elim⟩

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
/-- The Morse relations hold in cell data as soon as they do on the first elbows. -/
theorem CellData.morse_eval {D : CellData M} (h₁ : D.elbowCells.cupSaddle = 𝟙 D.coev)
    (h₂ : D.elbowCells.cupSaddleEv = 𝟙 D.ev) (h₃ : D.elbowCells.saddleCap = 𝟙 D.coev)
    (h₄ : D.elbowCells.saddleCapEv = 𝟙 D.ev) {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g}
    (h : cells.MorseRelation η θ) :
    evalCell (freeModel D.interpretation) η = evalCell (freeModel D.interpretation) θ := by
  cases h
  · apply h₁
  · apply h₂
  · apply h₃
  · apply h₄
  · apply ElbowCells.cupSaddle_turn_ofFirst _ _ _ _ _ h₁
  · apply ElbowCells.cupSaddleEv_turn_ofFirst _ _ _ _ _ h₂
  · apply ElbowCells.saddleCap_turn_ofFirst _ _ _ _ _ h₃
  · apply ElbowCells.saddleCapEv_turn_ofFirst _ _ _ _ _ h₄

/-- In coherent cell data all cusp flips hold. -/
theorem CellData.IsCoherent.cuspFlip_eq {D : CellData M} (hD : D.IsCoherent) {x y : M}
    {k l : x ⟶ y} {η θ : k ⟶ l} (h : D.elbowCells.CuspFlip η θ) : η = θ := by
  refine D.elbowCells.cuspFlip_eq_of_folds (ElbowCells.morseRelation_eq_of_first _ _ _ _ _
    hD.cupSaddle hD.cupSaddleEv hD.saddleCap hD.saddleCapEv) hD.cuspPlus_hom_inv ?_
        hD.cuspMinus_hom_inv ?_
    hD.cuspFlipPlus hD.cuspFlipPlusRev hD.cuspFlipMinus hD.cuspFlipMinusRev h
  · exact ElbowCells.congr_inv_hom _ _ _ hD.cuspPlus_inv_hom
  · exact ElbowCells.congr_inv_hom _ _ _ hD.cuspMinus_inv_hom

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
private theorem eval_flipCoev {D : CellData M} (hD : D.IsCoherent) :
    evalCell (freeModel D.interpretation) cells.flipCoevCuspSaddle =
      evalCell (freeModel D.interpretation) cells.flipCoevSaddleCusp := by
  refine Eq.trans ?_ ((hD.cuspFlip_eq .flipCoev).trans ?_) <;> rfl

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
private theorem eval_flipCoevRev {D : CellData M} (hD : D.IsCoherent) :
    evalCell (freeModel D.interpretation) cells.flipCoevCuspSaddleRev =
      evalCell (freeModel D.interpretation) cells.flipCoevSaddleCuspRev := by
  refine Eq.trans ?_ ((hD.cuspFlip_eq .flipCoevRev).trans ?_) <;> rfl

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
private theorem eval_flipCoevTurned {D : CellData M} (hD : D.IsCoherent) :
    evalCell (freeModel D.interpretation) cells.turn.flipCoevCuspSaddle =
      evalCell (freeModel D.interpretation) cells.turn.flipCoevSaddleCusp := by
  refine Eq.trans ?_ ((hD.cuspFlip_eq .flipCoevTurned).trans ?_) <;> rfl

set_option maxHeartbeats 4000000 in
-- The values of long pastings have to be unfolded.
private theorem eval_flipCoevTurnedRev {D : CellData M} (hD : D.IsCoherent) :
    evalCell (freeModel D.interpretation) cells.turn.flipCoevCuspSaddleRev =
      evalCell (freeModel D.interpretation) cells.turn.flipCoevSaddleCuspRev := by
  refine Eq.trans ?_ ((hD.cuspFlip_eq .flipCoevTurnedRev).trans ?_) <;> rfl

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- In coherent cell data every relation holds. -/
theorem CellData.relation_eval {D : CellData M} (hD : D.IsCoherent) {x y : Gen} {f g : x ⟶ y}
    {η θ : f ⟶ g} (h : Relation η θ) :
    evalCell (freeModel D.interpretation) η = evalCell (freeModel D.interpretation) θ := by
  cases h with
  | morse h => apply morse_eval hD.cupSaddle hD.cupSaddleEv hD.saddleCap hD.saddleCapEv h
  | swallowtail => apply hD.swallowtail
  | swallowtailRev => apply hD.swallowtailRev
  | swallowtailEv => apply hD.swallowtailEv
  | swallowtailEvRev => apply hD.swallowtailEvRev
  | cuspFlip h =>
    cases h
    · apply hD.cuspFlipPlus
    · apply hD.cuspFlipPlusRev
    · apply hD.cuspFlipMinus
    · apply hD.cuspFlipMinusRev
    · apply eval_flipCoev hD
    · apply eval_flipCoevRev hD
    · apply eval_flipCoevTurned hD
    · apply eval_flipCoevTurnedRev hD
  | cuspInversionPlus => apply hD.cuspPlus_hom_inv
  | cuspInversionPlus' => apply hD.cuspPlus_inv_hom
  | cuspInversionMinus => apply hD.cuspMinus_hom_inv
  | cuspInversionMinus' => apply hD.cuspMinus_inv_hom

/-- Coherent cell data as a model of the oriented presentation. -/
def CellData.toModel (D : CellData M) (hD : D.IsCoherent) : presentation.Model M where
  toInterpretation := D.interpretation
  rel h := CellData.relation_eval hD h

/-- The values of the generators in a model. -/
abbrev CellData.ofModel (I : presentation.Model M) : CellData M where
  plus := I.obj .plus
  minus := I.obj .minus
  ev := I.hom Elbow.ev
  coev := I.hom Elbow.coev
  saddle := ⟨I.hom₂ Cell.saddle, I.hom₂ Cell.saddle'⟩
  cup := I.hom₂ Cell.circleBirth
  cap := I.hom₂ Cell.circleDeath
  cuspPlus := ⟨I.hom₂ Cell.cuspPlusDeath, I.hom₂ Cell.cuspPlusBirth⟩
  cuspMinus := ⟨I.hom₂ Cell.cuspMinusDeath, I.hom₂ Cell.cuspMinusBirth⟩

/-- A relation holds in every model. -/
theorem eval_relation (I : presentation.Model M) {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g}
    (h : Relation η θ) :
    evalCell (freeModel I.toInterpretation) η = evalCell (freeModel I.toInterpretation) θ := by
  obtain ⟨η, rfl⟩ := Quotient.exists_rep η
  obtain ⟨θ, rfl⟩ := Quotient.exists_rep θ
  exact I.rel h

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- The values of the generators in a model are coherent. -/
theorem CellData.isCoherent_ofModel (I : presentation.Model M) :
    (CellData.ofModel I).IsCoherent where
  cupSaddle := by apply eval_relation I (.morse .cupSaddle)
  cupSaddleEv := by apply eval_relation I (.morse .cupSaddleEv)
  saddleCap := by apply eval_relation I (.morse .saddleCap)
  saddleCapEv := by apply eval_relation I (.morse .saddleCapEv)
  swallowtail := by apply eval_relation I .swallowtail
  swallowtailRev := by apply eval_relation I .swallowtailRev
  swallowtailEv := by apply eval_relation I .swallowtailEv
  swallowtailEvRev := by apply eval_relation I .swallowtailEvRev
  cuspFlipPlus := by apply eval_relation I (.cuspFlip .flip)
  cuspFlipPlusRev := by apply eval_relation I (.cuspFlip .flipRev)
  cuspFlipMinus := by apply eval_relation I (.cuspFlip .flipTurned)
  cuspFlipMinusRev := by apply eval_relation I (.cuspFlip .flipTurnedRev)
  cuspPlus_hom_inv := by apply eval_relation I .cuspInversionPlus
  cuspPlus_inv_hom := by apply eval_relation I .cuspInversionPlus'
  cuspMinus_hom_inv := by apply eval_relation I .cuspInversionMinus
  cuspMinus_inv_hom := by apply eval_relation I .cuspInversionMinus'

end Canon.Bord2.Oriented
