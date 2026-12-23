import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedCells

/-!
# Precoherent cell data for the oriented presentation

Cell data are precoherent when they satisfy the Morse relations, the swallowtails on the
coevaluation, one cusp flip and the cusp inversions. They form the models of a presentation with
the generators of the oriented one and fewer relations, in which the remaining relations can be
derived.

## Main definitions

* `Bord2.Oriented.CellData.IsPrecoherent`.
* `Bord2.Oriented.prePresentation`: the presentation by the relations of precoherent data.

## Main results

* `Bord2.Oriented.CellData.toPreModel`: precoherent data as a model.
-/

namespace Canon.Bord2.Oriented

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad
  SymmetricMonoidalPresentation SymmetricMonoidalPresentation.Free

/-- The relations of precoherent cell data. -/
inductive PreRelation : ∀ {x y : Gen} {f g : x ⟶ y}, (f ⟶ g) → (f ⟶ g) → Prop
  /-- The 2D Morse relations. -/
  | morse {x y : Gen} {f g : x ⟶ y} {η θ : f ⟶ g} (h : cells.MorseRelation η θ) : PreRelation η θ
  /-- The swallowtail on the coevaluation. -/
  | swallowtail : PreRelation cells.swallowtail (𝟙 (coev ≫ braiding ptPlus ptMinus))
  /-- The swallowtail on the coevaluation, permuted. -/
  | swallowtailRev : PreRelation cells.swallowtailRev (𝟙 (coev ≫ braiding ptPlus ptMinus))
  /-- The cusp flip at the positive point. -/
  | cuspFlip : PreRelation cells.flipCuspSaddle cells.flipSaddleCusp
  /-- A zigzag of the positive point cancelled, then created. -/
  | cuspInversionPlus :
      PreRelation (cells.cuspFst.hom ≫ cells.cuspFst.inv)
        (𝟙 (zigzagFst ev (coev ≫ braiding ptPlus ptMinus)))
  /-- A zigzag of the positive point created, then cancelled. -/
  | cuspInversionPlus' : PreRelation (cells.cuspFst.inv ≫ cells.cuspFst.hom) (𝟙 (𝟙 ptPlus))
  /-- A zigzag of the negative point cancelled, then created. -/
  | cuspInversionMinus :
      PreRelation (cells.cuspSnd.hom ≫ cells.cuspSnd.inv)
        (𝟙 (zigzagSnd ev (coev ≫ braiding ptPlus ptMinus)))
  /-- A zigzag of the negative point created, then cancelled. -/
  | cuspInversionMinus' : PreRelation (cells.cuspSnd.inv ≫ cells.cuspSnd.hom) (𝟙 (𝟙 ptMinus))

/-- The presentation by the relations of precoherent cell data. -/
def prePresentation : SymmetricMonoidalPresentation.{0} :=
  computad.presentation fun η θ ↦ PreRelation η θ

universe w v u

/-- The relations from which the others follow. -/
structure CellData.IsPrecoherent {M : Type u} [Bicategory.{w, v} M]
    [SymmetricMonoidalBicategoryData M] (D : CellData M) : Prop where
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
  /-- The cusp flip at the positive point. -/
  cuspFlipPlus : D.elbowCells.flipCuspSaddle = D.elbowCells.flipSaddleCusp
  /-- The cusps of the positive point are inverse. -/
  cuspPlus_hom_inv : D.cuspPlus.hom ≫ D.cuspPlus.inv = 𝟙 _
  /-- The cusps of the positive point are inverse. -/
  cuspPlus_inv_hom : D.cuspPlus.inv ≫ D.cuspPlus.hom = 𝟙 _
  /-- The cusps of the negative point are inverse. -/
  cuspMinus_hom_inv : D.cuspMinus.hom ≫ D.cuspMinus.inv = 𝟙 _
  /-- The cusps of the negative point are inverse. -/
  cuspMinus_inv_hom : D.cuspMinus.inv ≫ D.cuspMinus.hom = 𝟙 _

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

set_option maxHeartbeats 4000000 in
-- The values of the relations are long pastings that have to be unfolded.
/-- In precoherent cell data the relations of precoherence hold. -/
theorem CellData.preRelation_eval {D : CellData M} (hD : D.IsPrecoherent) {x y : Gen} {f g : x ⟶ y}
    {η θ : f ⟶ g} (h : PreRelation η θ) :
    evalCell (freeModel D.interpretation) η = evalCell (freeModel D.interpretation) θ := by
  cases h with
  | morse h => exact CellData.morse_eval hD.cupSaddle hD.cupSaddleEv hD.saddleCap hD.saddleCapEv h
  | swallowtail => exact hD.swallowtail
  | swallowtailRev => exact hD.swallowtailRev
  | cuspFlip => exact hD.cuspFlipPlus
  | cuspInversionPlus => exact hD.cuspPlus_hom_inv
  | cuspInversionPlus' => exact hD.cuspPlus_inv_hom
  | cuspInversionMinus => exact hD.cuspMinus_hom_inv
  | cuspInversionMinus' => exact hD.cuspMinus_inv_hom

/-- Precoherent cell data as a model. -/
def CellData.toPreModel (D : CellData M) (hD : D.IsPrecoherent) : prePresentation.Model M where
  toInterpretation := D.interpretation
  rel h := CellData.preRelation_eval hD h

end Canon.Bord2.Oriented
