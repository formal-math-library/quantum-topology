import Canon.TangleGeneral.Higher.Proofs.Birth.FormedMiddle
import Canon.TangleGeneral.Higher.Proofs.Meets.CarriedEnds
import Canon.TangleGeneral.Higher.Proofs.Meets.CarriedStar
import Canon.TangleGeneral.Higher.Proofs.Meets.Local
import Canon.TangleGeneral.Higher.Proofs.Meets.MovingMiddle
import Canon.TangleGeneral.Higher.Proofs.Pairs.StepModels

/-!
# The configurations of moved births with moving marks

Natural maps to squeeze move the configurations of births over any parameters and their long
boxes, and carry along moving marks which read the models, sheared and with any weights.  Once
they are formed the configurations lie in the middle of the step in a meet, their old data are the
moved old data of the marks, their long box is the start of the moved long boxes, and these leave
them for the earlier step through tangles outside the middle.  At the top axis this gives the
configurations of either sign.

## Main definitions

* `TangleGeneral.Higher.movedConfiguration`, `movedBend`: the configurations and the long boxes.
* `TangleGeneral.Higher.movedCells`: **the configurations in the middle of the step in a meet.**

## Main results

* `TangleGeneral.Higher.movedCells_old`, `cellPathEnd_movedBend`: they fit together.
* `TangleGeneral.Higher.not_mem_movedConfiguration_upperLeft`, `not_mem_movedBend_start`,
  `movedBend_mem_finish`, `not_mem_movedBend_middle`, `movedBend_mem_star`: their ends and stars.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Set
open HigherBord HigherTangle
open HigherCat (extSimplexTop)
open CobordismGeneral
open CobordismGeneral.Generation (cubeIndex cubePairIndex cubeOld cubeRegion cubeOld_le cubeCell_le
  cubeLong_le)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (IsOnBoundary pathEnds contDiff_edgeTime edgeTime_comp pairIntervals)
open TangleGeneral.Values (shape shapeMap)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)} {S : SSet.{0}}
  (A : ∀ {L : SimplexCategoryᵒᵖ}, S.obj L → (Fin (L.unop.len + 1) → ℝ) →
    (Fin (k + (m + 1)) → ℝ) →L[ℝ] (Fin (k + (m + 1)) → ℝ))
  (hA : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L), ContDiff ℝ ∞ (A z))
  (hpos : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) y, ∃ δ, IsRowPositive p (A z y) δ)
  (hAmap : ∀ {L L' : SimplexCategoryᵒᵖ} (φ : L ⟶ L') (z : S.obj L)
    (s : ExtSimplex L'.unop.len), A (S.map φ z) s.1 = A z (ExtSimplex.map φ.unop.toOrderHom s).1)
  (ι : S ⟶ (rowFrameSet k (m + 1) p : SSet.{0}))
  (μ : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)))
  (η : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Fin (k + (m + 2)) → ℝ))

/-- **The moved long boxes as a family.** -/
abbrev movedMovingFamily : MemberFamily k (m + 1) (S ⊗ Δ[1] : SSet.{0}) :=
  (movingFamily ι true).linearEnd
    (fun z q ↦ squeezePath p (A z.1 q.1) q.2)
    (fun z ↦ contDiff_squeezePath (hA z.1) (hpos z.1))
    (fun z w ↦ isUnit_squeezePath (hpos z.1 w.1).choose_spec w.2)
    (fun φ z s t ↦ congrArg (fun B ↦ squeezePath p B t) (hAmap φ z.1 s))
    fun _ _ ↦ squeezePath_zero _

/-- They are squeezed births. -/
theorem isSqueezedBirth_movedMovingFamily {L : SimplexCategoryᵒᵖ}
    (y : (S ⊗ Δ[1] : SSet.{0}).obj L) :
    ((movedMovingFamily A hA hpos hAmap ι).member y).IsSqueezedBirth p
      (pairAxisProfile true (Generation.edgeTime L.unop (SSet.stdSimplex.objEquiv y.2)))
      fun s ↦ ((movingFamily ι true).member y).dir s.1 :=
  (isFlatBirth_movingFamily ι true y).isSqueezedBirth_linearImage
    (A := A y.1) (P := fun q ↦ squeezePath p (A y.1 q.1) q.2) (fun _ ↦ rfl) (hpos y.1)
    (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (contDiff_squeezePath (hA y.1) (hpos y.1))
    (fun w ↦ isUnit_squeezePath (hpos y.1 w.1).choose_spec w.2) (fun _ ↦ squeezePath_zero _)
    contDiff_const

/-- **They are placed.** -/
theorem isPlacedOver_movedMovingFamily :
    (movedMovingFamily A hA hpos hAmap ι).IsPlacedOver (fun l ↦ longIntervals (k + m) l) (𝟙 _) :=
  fun x z ↦ (isSqueezedBirth_movedMovingFamily A hA hpos hAmap ι z).isPlaced_sheet
    (contDiff_pairAxisProfile true (contDiff_edgeTime _ _))
    (isPairPlaced_longIntervals x.down true fun _ ↦
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)

/-- **The marks of the moved families.** -/
abbrev movedMarks : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)) :=
  squeezedMarks A hA hpos hAmap η (shearedMarks A hA hpos hAmap μ)

/-- **The moved configurations with their marks.** -/
def movedConfiguration : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶
    markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)) :=
  movingMark (k := k) (n := m + 2)
    ((movedPairFamily ι A hA hpos hAmap).toTang pairIntervals_spatial
      (isPlacedOver_movedPairFamily_region A hA hpos hAmap ι))
    (movedMarks A hA hpos hAmap μ η)

/-- **The moved long boxes with their marks.** -/
def movedBend : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙ tensorRight (S ⊗ Δ[1]) ⟶
    markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)) :=
  movingMark (k := k) (n := m + 2)
    ((movedMovingFamily A hA hpos hAmap ι).toTang
      (fun f i ↦ longIntervals_spatial f i) (isPlacedOver_movedMovingFamily A hA hpos hAmap ι))
    (fst _ _ ≫ movedMarks A hA hpos hAmap μ η)

/-- **Their upper left box is new.** -/
theorem not_mem_movedConfiguration_upperLeft (L : SimplexCategoryᵒᵖ) (u : S.obj L) :
    ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      (((Functor.whiskerRight (upperLeftCell (k + m) ≫ shapeMap (cubeCell_le (k + m)))
          (tensorRight S) ≫ movedConfiguration A hA hpos hAmap ι μ η).app
            (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), u)) :=
  not_mem_linearImage_upperLeft (hIu := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hc := fun _ ↦ contDiff_const) (humap := fun _ _ _ ↦ rfl)
    (fun z ↦ isFlatBirth_pairFamily ι true z)
    (isPlacedOver_movedPairFamily_region A hA hpos hAmap ι) (movedMarks A hA hpos hAmap μ η) u
    (isSqueezedBirth_movedPair ι A hA hpos u (fun _ ↦ ⟨zero_le_one, le_rfl⟩) contDiff_const)

/-- **The moved long boxes start outside the earlier step.** -/
theorem not_mem_movedBend_start (L : SimplexCategoryᵒᵖ) (u : S.obj L) :
    ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      (((movedBend A hA hpos hAmap ι μ η).app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _),
        (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u)) :=
  not_mem_linearImage_bend_start (hIu := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hc := fun _ ↦ contDiff_const) (humap := fun _ _ _ ↦ rfl)
    (fun y ↦ isFlatBirth_movingFamily ι true y)
    (isPlacedOver_movedMovingFamily A hA hpos hAmap ι) (fst _ _ ≫ movedMarks A hA hpos hAmap μ η) _
    (isSqueezedBirth_movedMovingFamily A hA hpos hAmap ι _) fun _ ↦ rfl

/-- **They end in the earlier step.** -/
theorem movedBend_mem_finish (L : SimplexCategoryᵒᵖ) (u : S.obj L) :
    (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      (((movedBend A hA hpos hAmap ι μ η).app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _),
        (SSet.ι₁ : S ⟶ S ⊗ Δ[1]).app L u)) :=
  linearImage_bend_mem_finish (hIu := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hc := fun _ ↦ contDiff_const) (humap := fun _ _ _ ↦ rfl)
    (fun y ↦ isFlatBirth_movingFamily ι true y)
    (isPlacedOver_movedMovingFamily A hA hpos hAmap ι) (fst _ _ ≫ movedMarks A hA hpos hAmap μ η) _
    (isSqueezedBirth_movedMovingFamily A hA hpos hAmap ι _) fun _ ↦ rfl

/-- **Over neither end they are in the middle.** -/
theorem not_mem_movedBend_middle (L : SimplexCategoryᵒᵖ) (y : (S ⊗ Δ[1] : SSet.{0}).obj L)
    (hy : y ∉ (pathEnds S).obj L) :
    ¬ (markedSub (middleCondition k (m + 1) ((p : ℕ) + 1)) (baseMap 0 k (m + 2))).Mem
      (((movedBend A hA hpos hAmap ι μ η).app (op (cubeIndex (k + m + 2)))).app L
        (ULift.up (𝟙 _), y)) :=
  not_mem_linearImage_bend_middle (hIu := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hc := fun _ ↦ contDiff_const) (humap := fun _ _ _ ↦ rfl)
    (fun y ↦ isFlatBirth_movingFamily ι true y)
    (isPlacedOver_movedMovingFamily A hA hpos hAmap ι) (fst _ _ ≫ movedMarks A hA hpos hAmap μ η) y
    (isSqueezedBirth_movedMovingFamily A hA hpos hAmap ι y) hy

/-- **Off the boundary of the long box they are stars.** -/
theorem movedBend_mem_star (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (S ⊗ Δ[1])).obj d).obj L)
    (hz : ¬ IsOnBoundary (cubeIndex (k + m + 2)) z.1.down) :
    ((movedBend A hA hpos hAmap ι μ η).app d).app L z ∈
      (memberwisePart IsStarMember d).obj L :=
  (isSqueezedBirth_movedMovingFamily A hA hpos hAmap ι z.2).mem_memberwisePart_isStarMember
    (fun t ↦ injective_of_horizontalIncl (((movingFamily ι true).member z.2).turn_zero t ▸
      ((movingFamily ι true).member z.2).injective_turn (t, 0)))
    (contDiff_edgeTime _ _)
    (fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) z.1.down hz rfl _ _

section Middle

variable (hμ : ReadsModels ι μ)
  (hμ' : ∀ {L : SimplexCategoryᵒᵖ} (z : S.obj L) (s : ExtSimplex L.unop.len),
    ReadsTimedRows p ((show C(ExtSimplex L.unop.len, Mark k (m + 1)) from μ.app L z) s))
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hform : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S).obj K).obj L),
    (memberwiseSub (π := baseMap 0 k (m + 2))
      (HasBirthFormNear p (IsPairClass (fun i : s ↦ g i) p))
        (fun g' _ h ↦ h.restrict g')).Mem
          (((movedConfiguration A hA hpos hAmap ι μ η).app K).app L z))

include hμ hμ' hform

/-- **The configurations in the middle of the step in the meet**, when they are formed. -/
def movedCells : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight S ⟶
    (birthMiddle p (isCentreCondition_mem
      (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).toDiagram :=
  Sub.lift (movedConfiguration A hA hpos hAmap ι μ η) _ fun z ↦
    mem_oneNewSub_of_formed _ (hform z)
      (movedConfiguration_mem_middle A hA hpos hAmap ι μ η hμ hμ' z) (isCentreCondition_mem _)
      (formedSub_le_slopeMeet (fun _ ↦ toSubmodule_baseGrass) _ (hform z))

/-- They are the moved configurations. -/
theorem movedCells_ι :
    movedCells A hA hpos hAmap ι μ η hμ hμ' hform ≫ Sub.ι _ =
      movedConfiguration A hA hpos hAmap ι μ η :=
  rfl

/-- **Their old data are the moved old data.** -/
theorem movedCells_old :
    Functor.whiskerRight (shapeMap (cubeOld_le (k + m)) ≫ shapeMap (cubeCell_le (k + m)))
        (tensorRight S) ≫ movedCells A hA hpos hAmap ι μ η hμ hμ' hform =
      movedOldCells ι ((cubeOld_le (k + m)).trans (cubeCell_le (k + m))) A hA hpos hAmap η
          (shearedMarks A hA hpos hAmap μ)
          (fun z ↦ shearedMarks_mem A hA hpos hAmap μ ι
            ((cubeOld_le (k + m)).trans (cubeCell_le (k + m))) hμ z) ≫
        Sub.homOfLE (markedPart_le_birthMiddle (p := p) (isCentreCondition_mem
          (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))) := by
  have hle := (cubeOld_le (k + m)).trans (cubeCell_le (k + m))
  have e : (shape (cubeOld (k + m))).ι ≫ Values.corepToRepresentable _ =
      (shapeMap (cubeOld_le (k + m)) ≫ shapeMap (cubeCell_le (k + m))) ≫
        (shape (cubeRegion (k + m))).ι ≫ Values.corepToRepresentable _ := by
    simp only [← Category.assoc]
    exact congrArg (· ≫ _) (((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Sub.homOfLE_ι _))).trans (Sub.homOfLE_ι _)).symm
  rw [← cancel_mono (Sub.ι _), Category.assoc, Category.assoc, movedCells_ι, Sub.homOfLE_ι]
  exact ((whiskerRight_movingMark (N := k) (n := m + 2) _ _ _).trans
    (congrArg (movingMark · (movedMarks A hA hpos hAmap μ η))
      (MemberFamily.whiskerRight_toTang (k := k) (n := m + 1)
        (movedPairFamily ι A hA hpos hAmap) pairIntervals_spatial
        (isPlacedOver_movedPairFamily ι A hA hpos hAmap hle) _ e
        (isPlacedOver_movedPairFamily_region A hA hpos hAmap ι)))).trans
    (movedOldCells_ι (hw := fun z ↦ shearedMarks_mem A hA hpos hAmap μ ι hle hμ z) ..).symm

/-- **Their long box is the start of the moved long boxes.** -/
theorem cellPathEnd_movedBend :
    cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ movedBend A hA hpos hAmap ι μ η =
      Functor.whiskerRight (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m))) (tensorRight S) ≫
        movedCells A hA hpos hAmap ι μ η hμ hμ' hform ≫ Sub.ι _ := by
  ext K L ⟨e, u⟩
  let y : (S ⊗ Δ[1] : SSet.{0}).obj L := (SSet.ι₀ : S ⟶ S ⊗ Δ[1]).app L u
  have hflat : ((movingFamily ι true).member y).SameOn ((pairFamily ι true).member u) :=
    birthFamily_sameOn (fst _ Δ[1] ≫ ι) true
      (fun {L} (y : (S ⊗ Δ[1] : SSet.{0}).obj L) ↦ bendTime y)
      (fun _ ↦ contDiff_edgeTime _ _) (fun φ _ t ↦ edgeTime_comp φ.unop _ t)
      (SSet.ι₀ : S ⟶ S ⊗ Δ[1]) (fun _ _ ↦ 0)
      (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) u fun t ↦ by
        simpa [y] using bendTime_of_const (y := y) (e := 0) (fun _ ↦ rfl) t
  have hsame : ((movedMovingFamily A hA hpos hAmap ι).member y).SameOn
      ((movedPairFamily ι A hA hpos hAmap).member u) :=
    Member.linearImage_congr _ (fun q ↦ squeezePath p (A u q.1) q.2)
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩) (contDiff_squeezePath (hA u) (hpos u))
      (fun w ↦ isUnit_squeezePath (hpos u w.1).choose_spec w.2)
      (fun _ ↦ squeezePath_zero _) contDiff_const (u' := fun _ ↦ 1)
      (hI' := fun _ ↦ ⟨zero_le_one, le_rfl⟩) (hA' := contDiff_squeezePath (hA u) (hpos u))
      (hu' := fun w ↦ isUnit_squeezePath (hpos u w.1).choose_spec w.2)
      (h₀' := fun _ ↦ squeezePath_zero _) (hc' := contDiff_const) hflat (fun _ _ ↦ rfl) fun _ ↦ rfl
  exact congrArg (fun T ↦ movingValue
      (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from
        (movedMarks A hA hpos hAmap μ η).app L u)
      (((Labels.ofTang 0 k (m + 2)).app K).app L T))
    (hsame.tangle_eq (funext fun _ ↦ rfl) _ _)

end Middle

end TangleGeneral.Higher
