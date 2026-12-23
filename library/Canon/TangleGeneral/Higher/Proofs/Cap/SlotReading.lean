import Canon.TangleGeneral.Higher.Proofs.Cap.SlotFamily
import Canon.TangleGeneral.Higher.Proofs.Cap.Straight.FirstStep
import Canon.TangleGeneral.Higher.Proofs.Cap.Instance
import Canon.TangleGeneral.Higher.Proofs.Pairs.Degenerate

/-!
# Reading a slot of caps is a weak equivalence

The straightenings of the small bowls of a slot are tangles of the slot, so in the tangles of the
slot the bowls deform to the bowls of the cell over their frames.  As the bowls model the slot and
forgetting the marks is a weak equivalence, the new families of the slot are read in the turns of
planes by a weak equivalence.

## Main results

* `TangleGeneral.Higher.straighten_mem_slotRange`: straightenings stay in the slot.
* `TangleGeneral.Higher.isWeakEquivalence_slotReading_cap`: the readings of the slots.
* `TangleGeneral.Higher.isAttached_markedPart_cap`: the caps are attached at the first step.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous (markedTangles forgetValue insertValue constMark)
open TangleGeneral.Generation (OffBoundary newPart slotPart cellWith cellBoundaryWith
  cellBoundaryWithι IsAttached attachingMap)
open TangleGeneral.Labels (baseMap)
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  (t : OffBoundary (cellIndex (k + (n + 1)) (k + (n + 1))) K)

/-- The tangles of a slot of caps. -/
abbrev slotRange : SSet.Subcomplex
    ((Labels.Labelled (r := 0) (Labels.pathStart (baseMap 0 k (n + 1)))).obj K) :=
  SSet.Subcomplex.range (slotInclusion (baseMap 0 k (n + 1)) t ≫
    (forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K)

variable (v : Mark k n)

include v in
/-- **The straightenings of the small bowls stay in the slot.** -/
theorem straighten_mem_slotRange (L : SimplexCategoryᵒᵖ) (z : (slotSizes t).marked.obj L)
    (ξ : Progress L.unop.len) :
    ((Labels.ofTang 0 k (n + 1)).app K).app L (((slotBowls t).bowl z).straighten ξ) ∈
      (slotRange t).obj L := by
  let B := (slotBowls t).bowl z
  let u : (capSlot t).obj L := squeezedAt t z.1.1.1.1
  refine ⟨(isCentredStep_oneMinimumSub (k := k) (n := n) (baseMap 0 k (n + 1))).slotFamily
    (((constMark k (n + 1) v).app K).app L (B.straighten ξ))
    (B.constMark_straighten_mem_oneMinimumSub ξ v u.1.1 u.1.2.1 rfl)
    (B.exists_isPoint_slotAt_straighten ξ v t.1 fun _ ↦ rfl), ?_⟩
  exact congrArg (fun F ↦ (F.app K).app L (((Labels.ofTang 0 k (n + 1)).app K).app L
    (B.straighten ξ))) (Continuous.insertValue_forgetValue (π := baseMap 0 k (n + 1)) v)

include v in
/-- Forgetting the mark of a cap in a slot gives its framed tangle. -/
theorem forgetValue_capCellMap (L : SimplexCategoryᵒᵖ)
    (u : (smoothFrameSet k n : SSet.{0}).obj L) :
    ((forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K).app L
      (((capCellMap v).app K).app L (ULift.up t.1, u)) =
    ((Labels.ofTang 0 k (n + 1)).app K).app L ((capTang.app K).app L (ULift.up t.1, u)) :=
  congrArg (fun F ↦ (F.app K).app L (((Labels.ofTang 0 k (n + 1)).app K).app L
    ((capTang.app K).app L (ULift.up t.1, u))))
    (Continuous.insertValue_forgetValue (π := baseMap 0 k (n + 1)) v)

include v in
/-- The cells over frames as tangles of the slot. -/
theorem capSlotCell_toRange_ι :
    (capSlotCell v (fun z ↦ capMap_mem_oneMinimumSub v z) t ≫
        SSet.Subcomplex.toRange (slotInclusion (baseMap 0 k (n + 1)) t ≫
          (forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K)) ≫ (slotRange t).ι =
      capLeg t.1 ≫ (Labels.ofTang 0 k (n + 1)).app K :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ (forgetValue_capCellMap t v L)

include v in
/-- The bowls of the cell over the frames as tangles of the slot. -/
theorem cellSide :
    (((slotSizes t).proj ≫ slotFrames t) ≫
      capSlotCell v (fun z ↦ capMap_mem_oneMinimumSub v z) t ≫
        SSet.Subcomplex.toRange (slotInclusion (baseMap 0 k (n + 1)) t ≫
          (forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K)) ≫ (slotRange t).ι =
      (slotBowls t).framesMap ≫ capLeg t.1 ≫ (Labels.ofTang 0 k (n + 1)).app K :=
  (Category.assoc _ _ _).trans
    ((congrArg (((slotSizes t).proj ≫ slotFrames t) ≫ ·) (capSlotCell_toRange_ι t v)).trans
      (congrArg (· ≫ capLeg t.1 ≫ (Labels.ofTang 0 k (n + 1)).app K)
        (framesMap_slotBowls t).symm))

/-- The small bowls as tangles of the slot. -/
theorem bowlSide :
    (bowlsToSlot t ≫ SSet.Subcomplex.toRange (slotInclusion (baseMap 0 k (n + 1)) t ≫
      (forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K)) ≫ (slotRange t).ι =
      (slotBowls t).tangleMap ≫ (Labels.ofTang 0 k (n + 1)).app K :=
  SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    (congrArg (fun F ↦ (F.app K).app L (((forgetValue (baseMap 0 k (n + 1))
      (Mark k n)).app K).app L (squeezedAt t z.1.1.1.1).1.1))
        (Labels.tangIso 0 k (n + 1)).hom_inv_id).symm

include v in
/-- **Reading a slot of caps is a weak equivalence.** -/
theorem isWeakEquivalence_slotReading_cap :
    Canon.IsWeakEquivalence ((slotPart (isCentredStep_oneMinimumSub _).mem_of_simplicial
      (isCentredStep_oneMinimumSub _).slotMap t).ι ≫
        (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).reading (capTurnValue k n) K) := by
  have := contractibleSpace_mark k n
  refine isWeakEquivalence_capSlotReading v (fun z ↦ capMap_mem_oneMinimumSub v z) t
    (p := bowlsToSlot t ≫ SSet.Subcomplex.toRange (slotInclusion (baseMap 0 k (n + 1)) t ≫
      (forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K))
    ((slotSizes t).proj ≫ slotFrames t)
    ((isWeakEquivalence_bowlsToSlot t).comp
      (isWeakEquivalence_toRange_of_saturated (slotInclusion_injective t)
        (fun _ x u ↦ exists_slotInclusion_eq t x u) isWeakEquivalence_fromPreimage_marks)) ?_
  exact (slotBowls t).mk_capLeg_lift
    (a := ((slotSizes t).proj ≫ slotFrames t) ≫
      capSlotCell v (fun z ↦ capMap_mem_oneMinimumSub v z) t ≫
      SSet.Subcomplex.toRange (slotInclusion (baseMap 0 k (n + 1)) t ≫
        (forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K))
    (b := bowlsToSlot t ≫ SSet.Subcomplex.toRange (slotInclusion (baseMap 0 k (n + 1)) t ≫
        (forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K))
    ((Labels.ofTang 0 k (n + 1)).app K) (slotRange t) (cellSide t v) (bowlSide t)
    (straighten_mem_slotRange t v)

/-- **The caps are attached at the first step.** -/
theorem isAttached_markedPart_cap :
    IsAttached (cellBoundaryWithι (k + n) (smoothFrameSet k n : SSet.{0}))
      (attachingMap (capMap v) fun z ↦ capMap_mem_zero_iff v z :
        cellBoundaryWith (k + n) (smoothFrameSet k n : SSet.{0}) ⟶ (markedPart k n 0).toDiagram)
      (Sub.lift (capMap v) (markedPart k n 1) fun z ↦ capMap_mem v z)
      (Sub.homOfLE (monotone_markedPart (Nat.zero_le 1))) :=
  isAttached_markedPart v fun K t ↦ isWeakEquivalence_slotReading_cap (k := k) (n := n) (K := K) t v

end TangleGeneral.Higher
