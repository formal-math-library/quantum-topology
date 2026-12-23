import Canon.Other.Proofs.Lemmas.TQFT.Extended.Generator.CuspFlip
import Canon.Other.Proofs.Lemmas.TQFT.Extended.OrientedCells

/-!
# The oriented model of points and elbows

The points of opposite signs, the elbows between them, the saddles, the birth and death of a
circle and the cusps are coherent cell data for the oriented presentation.

## Main definitions

* `Bord2.Oriented.pointCellData a`: the values of the generators.
* `Bord2.Oriented.pointModel`: the model at the positive point.

## Main results

* `Bord2.Oriented.isCoherent_pointCellData`.
-/

open CategoryTheory Bicategory

noncomputable section

namespace Canon.Bord2.Oriented

open SymmetricMonoidalBicategoryData

universe u

variable {ε : Type u} [InvolutiveNeg ε] (a : ε)

/-- The elbows, Morse cells and cusps of a point of sign `a` and one of sign `-a`. -/
@[reducible]
def pointCellData : CellData (BordismPoints ε) where
  plus := BordismPoints.point a
  minus := BordismPoints.point (-a)
  ev := evHom a
  coev := coevHom a
  saddle := saddlePair a
  cup := circleBirth a
  cap := circleDeath a
  cuspPlus :=
    ⟨(cuspIso Set.subsingleton_singleton (isArcs_zigzag a).1).hom,
      (cuspIso Set.subsingleton_singleton (isArcs_zigzag a).1).inv⟩
  cuspMinus :=
    ⟨(cuspIso Set.subsingleton_singleton (isArcs_zigzag a).2).hom,
      (cuspIso Set.subsingleton_singleton (isArcs_zigzag a).2).inv⟩

variable {a}

/-- A pair of sweeps moved along sweeps is a pair of sweeps. -/
theorem isSweep_congr {X Y : BordismPoints ε} {f f' g g' : X ⟶ Y} {p : CellPair f g} (i : f' ≅ f)
    (j : g' ≅ g) [TwoCell.IsSweep i.hom] [TwoCell.IsSweep j.hom] (h : TwoCell.IsSweep p.hom)
    (h' : TwoCell.IsSweep p.inv) :
    TwoCell.IsSweep (p.congr i j).hom ∧ TwoCell.IsSweep (p.congr i j).inv :=
  have := TwoCell.isSweep_inv i
  have := TwoCell.isSweep_inv j
  ⟨TwoCell.isSweep_comp i.hom (p.hom ≫ j.inv), TwoCell.isSweep_comp j.hom (p.inv ≫ i.inv)⟩

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4000 in
set_option maxHeartbeats 2000000 in
-- The cusps of the turned elbows are long pastings, which have to be seen to be sweeps.
/-- The sixteen relations hold for points and elbows. -/
theorem isCoherent_pointCellData (a : ε) : (pointCellData a).IsCoherent := by
  let i := cuspIso Set.subsingleton_singleton (isArcs_zigzag a).1
  let j := cuspIso Set.subsingleton_singleton (isArcs_zigzag a).2
  have hi : TwoCell.IsSweep i.hom := isSweep_cuspIso _ _
  have hj : TwoCell.IsSweep j.hom := isSweep_cuspIso _ _
  have i₁ : TwoCell.IsSweep (pointCellData a).elbowCells.cuspFst.hom := isSweep_cuspIso _ _
  have j₁ : TwoCell.IsSweep (pointCellData a).elbowCells.cuspSnd.hom := isSweep_cuspIso _ _
  have i₂ : TwoCell.IsSweep (pointCellData a).elbowCells.cuspFst.inv :=
    @TwoCell.isSweep_inv _ _ _ _ _ _ i hi
  have j₂ : TwoCell.IsSweep (pointCellData a).elbowCells.cuspSnd.inv :=
    @TwoCell.isSweep_inv _ _ _ _ _ _ j hj
  obtain ⟨k₁, k₂⟩ : TwoCell.IsSweep (pointCellData a).elbowCells.cuspFst'.hom ∧
      TwoCell.IsSweep (pointCellData a).elbowCells.cuspFst'.inv := isSweep_congr _ _ i₁ i₂
  obtain ⟨l₁, l₂⟩ : TwoCell.IsSweep (pointCellData a).elbowCells.cuspSnd'.hom ∧
      TwoCell.IsSweep (pointCellData a).elbowCells.cuspSnd'.inv := isSweep_congr _ _ j₁ j₂
  have : TwoCell.IsSweep (pointCellData a).turnedCells.cuspFst.hom := l₁
  have : TwoCell.IsSweep (pointCellData a).turnedCells.cuspFst.inv := l₂
  have : TwoCell.IsSweep (pointCellData a).turnedCells.cuspFst'.hom := j₁
  have : TwoCell.IsSweep (pointCellData a).turnedCells.cuspFst'.inv := j₂
  have hF := cuspFlip_eq (a := a) rfl (pointCellData a).elbowCells (isSaddle_saddlePair a)
    (isTurn_saddleTurn (saddlePair a)) (isArcs_evaluation a) ((isArcs_evaluation a).arcs_comp _)
  have hF' := cuspFlip_eq (a := -a) (neg_neg a).symm (pointCellData a).turnedCells
    (isSaddle_saddleTurn a) (isTurn_saddleTurn (saddlePair a)).symm
    ((isArcs_evaluation a).arcs_comp _) (isArcs_evaluation a)
  have hS := swallowtail_eq_id (pointCellData a).elbowCells (isArcs_turnedCoevaluation a)
    (isArcs_evaluation a)
  exact {
    cupSaddle := cupSaddle_eq_id a _ rfl rfl
    cupSaddleEv := cupSaddleEv_eq_id a _ rfl rfl
    saddleCap := saddleCap_eq_id a _ rfl rfl
    saddleCapEv := saddleCapEv_eq_id a _ rfl rfl
    swallowtail := hS.1
    swallowtailRev := hS.2.1
    swallowtailEv := hS.2.2.1
    swallowtailEvRev := hS.2.2.2
    cuspFlipPlus := hF.1
    cuspFlipPlusRev := hF.2
    cuspFlipMinus := hF'.1
    cuspFlipMinusRev := hF'.2
    cuspPlus_hom_inv := Iso.hom_inv_id _
    cuspPlus_inv_hom := Iso.inv_hom_id _
    cuspMinus_hom_inv := Iso.hom_inv_id _
    cuspMinus_inv_hom := Iso.inv_hom_id _ }

/-- The oriented presentation modelled by the positive and negative points and their elbows. -/
abbrev pointModel : presentation.Model (BordismPoints ℤˣ) :=
  (pointCellData (1 : ℤˣ)).toModel (isCoherent_pointCellData 1)

end Canon.Bord2.Oriented
