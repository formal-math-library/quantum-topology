import Canon.TangleGeneral.Higher.Proofs.Birth.FormedMiddle
import Canon.TangleGeneral.Higher.Proofs.Meets.CarriedEnds
import Canon.TangleGeneral.Higher.Proofs.Meets.CarriedStar
import Canon.TangleGeneral.Higher.Proofs.Meets.Local
import Canon.TangleGeneral.Higher.Proofs.Meets.MeetPath
import Canon.TangleGeneral.Higher.Proofs.Meets.MovedFormed
import Canon.TangleGeneral.Higher.Proofs.Pairs.StepModels

/-!
# The configurations of the step of births in a meet

Below the top axis the configurations of births over the parameters of a meet, moved by the chosen
maps and marked with the squeezed marks, lie in the middle of the step in the meet once they are
formed: they have the data of the flat ones with the sheared marks.  Their old data are the moved
old data of births, their long box is the start of the moved long boxes, and these leave the
configuration for the earlier step through tangles outside the middle.

## Main definitions

* `TangleGeneral.Higher.meetConfiguration`, `meetBend`: the configurations and the long boxes.
* `TangleGeneral.Higher.meetCells`: **the configurations in the middle of the step in the meet.**
* `TangleGeneral.Higher.meetOldCells`: their old data in the earlier step.

## Main results

* `TangleGeneral.Higher.meetConfiguration_mem_middle`: **they are in the middle.**
* `TangleGeneral.Higher.meetConfiguration_mem_formed`, `meetBend_mem_birthFormed`: they are formed.
* `TangleGeneral.Higher.meetCells_old`, `cellPathEnd_meetBend`: they fit together.
* `TangleGeneral.Higher.not_mem_meetBend_start`, `meetBend_mem_finish`,
  `not_mem_meetBend_middle`, `meetBend_mem_star`: their ends and stars.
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
open TangleGeneral.Values (shape shapeMap corepToRepresentable)
open TangleGeneral.Continuous
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {p : Fin (m + 2)}
  {g : ℕ → Matrix (Fin (k + (m + 1))) (Fin (k + (m + 1))) ℝ} {s : Finset ℕ}
  (hp : (p : ℕ) ≤ m) (hone : ∃ i : s, g i = 1) (v : Mark k (m + 1))

variable (p g s) in
/-- The parameters of the step in the meet. -/
abbrev meetParameters : SSet.{0} := (meetFrameSet p fun i : s ↦ g i : SSet.{0})

/-- **The moved configurations with their marks.** -/
def meetConfiguration :
    (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight (meetParameters p g s) ⟶
    markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)) :=
  movingMark (k := k) (n := m + 2)
    ((meetPairFamily (g := fun i : s ↦ g i) p hone).toTang pairIntervals_spatial
      (isPlacedOver_meetPairFamily hone))
    (meetMarks hone v)

/-- **The moved long boxes with their marks.** -/
def meetBend : HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (meetParameters p g s ⊗ Δ[1]) ⟶
    markedTangles (k := k) (n := m + 2) (baseMap 0 k (m + 2)) (Mark k (m + 1)) :=
  movingMark (k := k) (n := m + 2)
    ((meetMovingFamily (g := fun i : s ↦ g i) p hone).toTang
      (fun f i ↦ longIntervals_spatial f i) (isPlacedOver_meetMovingFamily hone))
    (fst _ _ ≫ meetMarks hone v)

section Formed

variable {v} (hv : ReadsRows p v) (hv₂ : v.2.1.1 = 1) (hv₃ : v.2.2 = 0)
  (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)

include hp hv hv₂ hv₃ hlast

/-- **The configurations are formed** in the class of the pairs of the matrices of the meet. -/
theorem meetConfiguration_mem_formed {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + m))).toDiagram ⋙
      tensorRight (meetParameters p g s)).obj K).obj L) :
    (memberwiseSub (π := baseMap 0 k (m + 2))
      (HasBirthFormNear p (IsPairClass (fun i : s ↦ g i) p))
        (fun g' _ h ↦ h.restrict g')).Mem (((meetConfiguration hone v).app K).app L z) :=
  (meetPairFamily_mem_birthFormedSub hp hone hv hv₂ hv₃ hlast (Sub.full _) z trivial).1

/-- **The long boxes are formed** in the meet. -/
theorem meetBend_mem_birthFormed (L : SimplexCategoryᵒᵖ)
    (y : (meetParameters p g s ⊗ Δ[1] : SSet.{0}).obj L) :
    (birthFormedSub (baseMap 0 k (m + 2)) p (IsPairClass (fun i : s ↦ g i) p)
      (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2)))).Mem
        (((meetBend hone v).app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), y)) :=
  let z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (meetParameters p g s ⊗ Δ[1])).obj (op (cubeIndex (k + m + 2)))).obj L :=
    (ULift.up (𝟙 _), y)
  have h := (meetMovingFamily_mem_birthFormedSub hp hone hv hv₂ hv₃ hlast (Sub.full _) z trivial).1
  ⟨h, formedSub_le_slopeMeet (fun _ ↦ toSubmodule_baseGrass) _ h⟩

end Formed

section Middle

variable {v} (hv : ReadsRows p v) (hlast : ∀ b, b ≤ p → v.1 b ⬝ᵥ lastUnit k (m + 1) = 0)

include hp hv hlast

/-- **The moved configurations are in the middle of the step.** -/
theorem meetConfiguration_mem_middle {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ}
    (z : (((shape (cubeRegion (k + m))).toDiagram ⋙
      tensorRight (meetParameters p g s)).obj K).obj L) :
    (markedSub (middleCondition k (m + 1) ((p : ℕ) + 1)) (baseMap 0 k (m + 2))).Mem
      (((meetConfiguration hone v).app K).app L z) :=
  MemberFamily.mem_classCondition_linearImage (pairFamily (meetInclusion p fun i : s ↦ g i) true)
    (A := squeezeMoves (p := p) fun z ↦ meetValue hone z)
    (hA := fun z ↦ contDiff_squeezePath (contDiff_meetValue hone z)
      (exists_isRowPositive_meetValue hone z))
    (hu := fun z w ↦
      isUnit_squeezePath (exists_isRowPositive_meetValue hone z w.1).choose_spec w.2)
    (h₀ := fun _ _ ↦ squeezePath_zero _)
    (hAmap := fun φ z s t ↦ congrArg (fun B ↦ squeezePath p B t) (meetValue_map hone z φ s))
    pairIntervals_spatial (isPlacedOver_pairFamily _) (meetWeights hone)
    (meetShearMarks hone v)
    (fun {K L} z ↦ by
      let w : meetParameters p g s ⟶
          ContinuousMap.yonedaPresheaf extSimplexTop (Mark k (m + 1)) :=
        { app := fun L ↦ ↾fun _ ↦ ContinuousMap.const _ v }
      refine movingMark_mem_of_good (m := m + 1) _ (w := w) (fun z t U e h ↦
        good_middleCondition_shearRowMark
          (exists_isRowPositive_meetValue hone z t.1).choose_spec
          (readsTimedRows_of_readsRows hv hlast) h) z ?_
      have hflat := isFlatBirth_pairFamily (meetInclusion p fun i : s ↦ g i) true z.2
      exact hflat.tangle_movingMark_mem_of_reads (contDiff_pairAxisProfile true contDiff_const)
        (isPairPlaced_pairIntervals z.1.1.unop z.1.2) _ (ContinuousMap.const _ v)
        (fun t ↦ hflat.readsBasis_of_readsRows hp hv t)
        fun t X hd _ J hneg hpos _ ↦ isBeforeBirths_iff.2
          ((deriv_deriv_pairAxisProfile_ne_zero hd).lt_or_gt.elim (fun e ↦ Or.inr (hneg e))
            fun e ↦ Or.inl (J.isInFiltration_succ.2 (Or.inl ⟨_, le_rfl, hpos e⟩))))
    (fun _ _ ↦ 1) (fun _ _ ↦ ⟨zero_le_one, le_rfl⟩) (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl)
    (isPlacedOver_meetPairFamily hone)
    (fun x z _ _ h0 hb ↦
      (Member.IsSqueezedBirth.mem_boxFamily_iff (isFlatBirth_pairFamily _ true z)
        (isSqueezedBirth_meetPairFamily hone z) (contDiff_pairAxisProfile true contDiff_const)
        (isPairPlaced_pairIntervals x.1.unop x.2) h0).1 hb) z

variable (hform : ∀ {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : (((shape (cubeRegion (k + m))).toDiagram ⋙
    tensorRight (meetParameters p g s)).obj K).obj L),
  (memberwiseSub (π := baseMap 0 k (m + 2))
    (HasBirthFormNear p (IsPairClass (fun i : s ↦ g i) p))
      (fun g' _ h ↦ h.restrict g')).Mem (((meetConfiguration hone v).app K).app L z))

include hform

/-- **The configurations in the middle of the step in the meet**, when they are formed. -/
def meetCells : (shape (cubeRegion (k + m))).toDiagram ⋙ tensorRight (meetParameters p g s) ⟶
    (birthMiddle p (isCentreCondition_mem
      (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))).toDiagram :=
  Sub.lift (meetConfiguration hone v) _ fun z ↦
    mem_oneNewSub_of_formed _ (hform z) (meetConfiguration_mem_middle hp hone hv hlast z)
      (isCentreCondition_mem _)
      (formedSub_le_slopeMeet (fun _ ↦ toSubmodule_baseGrass) _ (hform z))

/-- They are the moved configurations. -/
theorem meetCells_ι :
    meetCells hp hone hv hlast hform ≫ Sub.ι _ = meetConfiguration hone v :=
  rfl

omit hlast hform

/-- **Their old data in the earlier step**: the moved old data of births with sheared marks. -/
def meetOldCells : (shape (cubeOld (k + m))).toDiagram ⋙ tensorRight (meetParameters p g s) ⟶
    (markedPart k (m + 1) ((p : ℕ) + 1)).toDiagram :=
  movedOldCells (meetInclusion p fun i : s ↦ g i)
    ((cubeOld_le (k + m)).trans (cubeCell_le (k + m))) (fun z ↦ meetValue hone z)
    (fun z ↦ contDiff_meetValue hone z) (fun z ↦ exists_isRowPositive_meetValue hone z)
    (fun φ z s ↦ meetValue_map hone z φ s) (meetWeights hone) (meetShearMarks hone v)
    fun z ↦ shearMarks_mem _ _ _ _ _ _ hp hv z

include hlast hform

/-- **Their old data are those of the step.** -/
theorem meetCells_old :
    Functor.whiskerRight (shapeMap (cubeOld_le (k + m)) ≫ shapeMap (cubeCell_le (k + m)))
        (tensorRight (meetParameters p g s)) ≫ meetCells hp hone hv hlast hform =
      meetOldCells hp hone hv ≫ Sub.homOfLE (markedPart_le_birthMiddle (p := p)
        (isCentreCondition_mem
          (markedSub (slopeMeet k (m + 1) g ((p : ℕ) + 1) s) (baseMap 0 k (m + 2))))) := by
  have e : (shape (cubeOld (k + m))).ι ≫ corepToRepresentable _ =
      (shapeMap (cubeOld_le (k + m)) ≫ shapeMap (cubeCell_le (k + m))) ≫
        (shape (cubeRegion (k + m))).ι ≫ corepToRepresentable _ := by
    simp only [← Category.assoc]
    exact congrArg (· ≫ _) (((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (Sub.homOfLE_ι _))).trans (Sub.homOfLE_ι _)).symm
  rw [← cancel_mono (Sub.ι _), Category.assoc, Category.assoc, meetCells_ι, Sub.homOfLE_ι]
  exact ((whiskerRight_movingMark (N := k) (n := m + 2) _ _ _).trans
    (congrArg (movingMark · (meetMarks hone v))
      (MemberFamily.whiskerRight_toTang (k := k) (n := m + 1)
        (meetPairFamily (g := fun i : s ↦ g i) p hone) pairIntervals_spatial
        (isPlacedOver_movedPairFamily _ _ _ _ _
          ((cubeOld_le (k + m)).trans (cubeCell_le (k + m)))) _ e
        (isPlacedOver_meetPairFamily hone)))).trans
    (movedOldCells_ι (hw := fun z ↦ shearMarks_mem _ _ _ _ _ _ hp hv z) ..).symm

/-- **Their long box is the start of the moved long boxes.** -/
theorem cellPathEnd_meetBend :
    cellPathEnd (cubeIndex (k + m + 2)) SSet.ι₀ ≫ meetBend hone v =
      Functor.whiskerRight (longCell (k + m) ≫ shapeMap (cubeLong_le (k + m)))
        (tensorRight (meetParameters p g s)) ≫ meetCells hp hone hv hlast hform ≫ Sub.ι _ := by
  ext K L ⟨e, u⟩
  let ι := meetInclusion p fun i : s ↦ g i
  let y : (meetParameters p g s ⊗ Δ[1] : SSet.{0}).obj L :=
    (SSet.ι₀ : meetParameters p g s ⟶ meetParameters p g s ⊗ Δ[1]).app L u
  have hflat : ((movingFamily ι true).member y).SameOn ((pairFamily ι true).member u) :=
    birthFamily_sameOn (fst _ Δ[1] ≫ ι) true
      (fun {L} (y : (meetParameters p g s ⊗ Δ[1] : SSet.{0}).obj L) ↦ bendTime y)
      (fun _ ↦ contDiff_edgeTime _ _) (fun φ _ t ↦ edgeTime_comp φ.unop _ t)
      (SSet.ι₀ : meetParameters p g s ⟶ meetParameters p g s ⊗ Δ[1]) (fun _ _ ↦ 0)
      (fun _ ↦ contDiff_const) (fun _ _ _ ↦ rfl) u fun t ↦ by
        simpa [y] using bendTime_of_const (y := y) (e := 0) (fun _ ↦ rfl) t
  have hsame : ((meetMovingFamily (g := fun i : s ↦ g i) p hone).member y).SameOn
      ((meetPairFamily (g := fun i : s ↦ g i) p hone).member u) :=
    Member.linearImage_congr _ (fun q ↦ squeezePath p (meetValue hone u q.1) q.2)
      (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      (contDiff_squeezePath (contDiff_meetValue hone u)
        (exists_isRowPositive_meetValue hone u))
      (fun w ↦ isUnit_squeezePath (exists_isRowPositive_meetValue hone u w.1).choose_spec w.2)
      (fun _ ↦ squeezePath_zero _) contDiff_const (u' := fun _ ↦ 1)
      (hI' := fun _ ↦ ⟨zero_le_one, le_rfl⟩)
      (hA' := contDiff_squeezePath (contDiff_meetValue hone u)
        (exists_isRowPositive_meetValue hone u))
      (hu' := fun w ↦
        isUnit_squeezePath (exists_isRowPositive_meetValue hone u w.1).choose_spec w.2)
      (h₀' := fun _ ↦ squeezePath_zero _) (hc' := contDiff_const) hflat (fun _ _ ↦ rfl) fun _ ↦ rfl
  exact congrArg (fun T ↦ movingValue
      (show C(ExtSimplex L.unop.len, Mark k (m + 1)) from (meetMarks hone v).app L u)
      (((Labels.ofTang 0 k (m + 2)).app K).app L T))
    (hsame.tangle_eq (funext fun _ ↦ rfl) _ _)

end Middle

/-- **The moved long boxes start outside the earlier step.** -/
theorem not_mem_meetBend_start (L : SimplexCategoryᵒᵖ) (u : (meetParameters p g s).obj L) :
    ¬ (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      (((meetBend hone v).app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _),
        (SSet.ι₀ : meetParameters p g s ⟶ meetParameters p g s ⊗ Δ[1]).app L u)) :=
  not_mem_linearImage_bend_start (hIu := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hc := fun _ ↦ contDiff_const) (humap := fun _ _ _ ↦ rfl)
    (fun y ↦ isFlatBirth_movingFamily (meetInclusion p fun i : s ↦ g i) true y)
    (isPlacedOver_meetMovingFamily hone) (fst _ _ ≫ meetMarks hone v) _
    (isSqueezedBirth_meetMovingFamily hone _) fun _ ↦ rfl

/-- **They end in the earlier step.** -/
theorem meetBend_mem_finish (L : SimplexCategoryᵒᵖ) (u : (meetParameters p g s).obj L) :
    (markedPart k (m + 1) ((p : ℕ) + 1)).Mem
      (((meetBend hone v).app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _),
        (SSet.ι₁ : meetParameters p g s ⟶ meetParameters p g s ⊗ Δ[1]).app L u)) :=
  linearImage_bend_mem_finish (hIu := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hc := fun _ ↦ contDiff_const) (humap := fun _ _ _ ↦ rfl)
    (fun y ↦ isFlatBirth_movingFamily (meetInclusion p fun i : s ↦ g i) true y)
    (isPlacedOver_meetMovingFamily hone) (fst _ _ ≫ meetMarks hone v) _
    (isSqueezedBirth_meetMovingFamily hone _) fun _ ↦ rfl

/-- **Over neither end they are in the middle.** -/
theorem not_mem_meetBend_middle (L : SimplexCategoryᵒᵖ)
    (y : (meetParameters p g s ⊗ Δ[1] : SSet.{0}).obj L)
    (hy : y ∉ (pathEnds (meetParameters p g s)).obj L) :
    ¬ (markedSub (middleCondition k (m + 1) ((p : ℕ) + 1)) (baseMap 0 k (m + 2))).Mem
      (((meetBend hone v).app (op (cubeIndex (k + m + 2)))).app L (ULift.up (𝟙 _), y)) :=
  not_mem_linearImage_bend_middle (hIu := fun _ _ ↦ ⟨zero_le_one, le_rfl⟩)
    (hc := fun _ ↦ contDiff_const) (humap := fun _ _ _ ↦ rfl)
    (fun y ↦ isFlatBirth_movingFamily (meetInclusion p fun i : s ↦ g i) true y)
    (isPlacedOver_meetMovingFamily hone) (fst _ _ ≫ meetMarks hone v) y
    (isSqueezedBirth_meetMovingFamily hone y) hy

/-- **Off the boundary of the long box they are stars.** -/
theorem meetBend_mem_star (d : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ) {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (cubeIndex (k + m + 2)) ⋙
      tensorRight (meetParameters p g s ⊗ Δ[1])).obj d).obj L)
    (hz : ¬ IsOnBoundary (cubeIndex (k + m + 2)) z.1.down) :
    ((meetBend hone v).app d).app L z ∈ (memberwisePart IsStarMember d).obj L :=
  (isSqueezedBirth_meetMovingFamily hone z.2).mem_memberwisePart_isStarMember
    (fun t ↦ injective_of_horizontalIncl
      (((movingFamily (meetInclusion p fun i : s ↦ g i) true).member z.2).turn_zero t ▸
        ((movingFamily (meetInclusion p fun i : s ↦ g i) true).member z.2).injective_turn (t, 0)))
    (contDiff_edgeTime _ _)
    (fun _ ↦ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) z.1.down hz rfl _ _

end TangleGeneral.Higher

end
