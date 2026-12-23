import Canon.TangleGeneral.Generation.Proofs.Arc.SignedReading
import Canon.TangleGeneral.Generation.Proofs.Arc.ToSlot
import Canon.TangleGeneral.Generation.Proofs.Steps.SignedReading

/-!
# Downward framed arcs in the slots of the maxima

The marked family of a downward framed arc whose mark does not vanish on the direction at the
extremum has one marked maximum in each member.  So these arcs map into the new families of the
step to the maxima in the slot of their gaps, and there the turns with signs at the centres are
those of the arcs.

## Main definitions

* `TangleGeneral.Generation.signedArcToSlot`: the arcs as new families of the slot of their gaps.

## Main results

* `TangleGeneral.Generation.FramedArc.isMaximum_toMarked`: the extremum is a marked maximum.
* `TangleGeneral.Generation.signedArcToSlot_signedReading`: the reading of the arcs.
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle
open TangleGeneral.Local (Sub)
open scoped Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

namespace FramedArc

variable {l : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool}

/-- The mark on the velocity at the extremum is the speed times the mark on the direction. -/
theorem mark_dotProduct_velocity (A : FramedArc K c up l) (s : ExtSimplex l) :
    A.mark (0, s) ⬝ᵥ A.arc.velocity s 0 =
      ‖boxVector (A.arc.velocity s 0)‖ * A.markValue s := by
  have e : A.arc.velocity s 0 = ‖boxVector (A.arc.velocity s 0)‖ • A.direction (0, s) :=
    funext fun i ↦ congrArg (fun u : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) ↦ u (Sum.inr i))
      (A.lift_zero 0 s)
  conv_lhs => rw [e]
  exact dotProduct_smul _ _ _

/-- The height turns down at the extremum of a downward arc. -/
theorem heightDeriv_coord_neg (A : FramedArc K c false l) (s : ExtSimplex l) :
    heightDeriv (A.arc.coord s) 2 < 0 := by
  rw [A.heightDeriv_coord]
  refine mul_neg_of_pos_of_neg two_pos (sub_neg.2 ?_)
  exact (A.arc.gap_subset_span (Fin.last k) s (Ioo_subset_Icc_self (A.arc.centre_mem s))).1

/-- **The extremum of a downward arc is a marked maximum** where the mark does not vanish on its
direction. -/
theorem isMaximum_toMarked (A : FramedArc K c false l) {s : ExtSimplex l}
    (h : A.markValue s ≠ 0) :
    IsMaximum A.toMarked.M ((0 : Fin 0 → ℝ), A.arc.coord s 0, s)
      (A.toMarked.markAt (A.coord_mem_toMarked 0 s)) := by
  refine ⟨(A.isHorizontal_toMarked_iff 0 s).2 rfl, _, A.isCurveAt_coord s,
    A.heightDeriv_coord_neg s, ?_⟩
  rw [show A.toMarked.markAt (A.coord_mem_toMarked 0 s) = A.mark (0, s) from A.mark_memberPoint 0 s]
  change A.mark (0, s) ⬝ᵥ A.arc.velocity s 0 ≠ 0
  rw [A.mark_dotProduct_velocity]
  refine mul_ne_zero (norm_ne_zero_iff.2 fun e ↦ ?_) h
  exact A.arc.velocity_ne_zero s 0 (funext fun i ↦ congrArg (fun u ↦ u (Sum.inr i)) e)

/-- The extremum of a downward arc is no minimum. -/
theorem not_isMinimum_toMarked (A : FramedArc K c false l) (s : ExtSimplex l) :
    ¬ minimumPoint A.toMarked.M ((0 : Fin 0 → ℝ), A.arc.coord s 0, s)
      (A.toMarked.markAt (A.coord_mem_toMarked 0 s)) := by
  rintro ⟨hh, d, hd, hd'⟩
  obtain ⟨a, -, -, ha, -⟩ := (A.isCurveAt_coord s).exists_scale A.toMarked.toPBordSimplex
    (A.coord_mem_toMarked 0 s) hh hd
  nlinarith [A.heightDeriv_coord_neg s, sq_nonneg a]

/-- The pairing of the family at the extremum is that of the arc. -/
theorem markPairing_memberPoint (A : FramedArc K c up l) (s : ExtSimplex l) :
    markPairing A.toMarked (A.memberPoint 0 s) = A.markValue s := by
  change A.toMarked.mark (A.memberPoint 0 s) ⬝ᵥ _ = A.mark (0, s) ⬝ᵥ A.direction (0, s)
  rw [A.mark_memberPoint]
  refine congrArg (A.mark (0, s) ⬝ᵥ ·) (funext fun i ↦ ?_)
  rw [A.tangentLift_toMarked, A.timeOf_memberPoint]
  rfl

end FramedArc

variable {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} (c : ∀ i, Fin (K.unop i).len)
  {L : SimplexCategoryᵒᵖ}

/-- A downward arc with a mark nonzero at the extremum is a family with one marked maximum in
each member. -/
theorem toMarked_mem_oneMaximum (A : FramedArc (fun i ↦ (K.unop i).len) c false L.unop.len)
    (h : ∀ s, A.markValue s ≠ 0) : (oneMaximum k).Mem (K := K) (l := L) A.toMarked := by
  refine ⟨fun x hx hh ↦ ?_, Or.inr ⟨A.hasCentre_toMarked fun s ↦ A.not_isMinimum_toMarked s,
    A.isArcMember_toMarked fun s ↦ A.not_isMinimum_toMarked s⟩⟩
  obtain ⟨x₀, y, s⟩ := x
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  obtain ⟨v, rfl⟩ : y ∈ range (A.arc.coord s) := A.memberSet_toMarked s ▸ hx
  obtain rfl := (A.isHorizontal_toMarked_iff v s).1 hh
  exact Or.inr (A.isMaximum_toMarked (h s))

/-- It has not only minima. -/
theorem toMarked_not_mem_minimaCurves
    (A : FramedArc (fun i ↦ (K.unop i).len) c false L.unop.len) :
    ¬ (minimaCurves k).Mem (K := K) (l := L) A.toMarked := fun h ↦
  A.not_isMinimum_toMarked (ExtSimplex.vertex 0)
    (h _ (A.coord_mem_toMarked 0 (ExtSimplex.vertex 0))
      ((A.isHorizontal_toMarked_iff 0 _).2 rfl))

/-- Downward arcs with marks nonzero at the extrema as new families of the step to the maxima. -/
def signedArcToNew : (signedArcSet (fun i ↦ (K.unop i).len) c false : SSet.{0}) ⟶
    (newPart (isCentredStep_oneMaximum k).mem_of_simplicial K : SSet.{0}) where
  app _ := ↾fun A ↦ ⟨FramedArc.toMarked A.1,
    toMarked_mem_oneMaximum c A.1 A.2, toMarked_not_mem_minimaCurves c A.1⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun A ↦
    Subtype.ext (FramedArc.toMarked_spatial A.1 f.unop.toOrderHom)

/-- Their slot is that of their gaps. -/
theorem slotMap_signedArcToNew
    (A : (signedArcSet (fun i ↦ (K.unop i).len) c false : SSet.{0}).obj L) :
    (isCentredStep_oneMaximum k).slot ((signedArcToNew c).app L A) =
      ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩ := by
  let B : FramedArc (fun i ↦ (K.unop i).len) c false L.unop.len := A.1
  refine Subtype.ext (((isCentredStep_oneMaximum k).slot_eq _
    ((B.isNewPoint_toMarked_iff (fun s ↦ B.not_isMinimum_toMarked s)
      ((0 : Fin 0 → ℝ), B.arc.coord (ExtSimplex.vertex 0) 0,
        ExtSimplex.vertex 0)).2 rfl)).trans ?_)
  exact slotAt_coord_zero B.arc _

/-- **Downward arcs with marks nonzero at the extrema as the new families of the slot of their
gaps.** -/
def signedArcToSlot : (signedArcSet (fun i ↦ (K.unop i).len) c false : SSet.{0}) ⟶
    (slotPart (isCentredStep_oneMaximum k).mem_of_simplicial (isCentredStep_oneMaximum k).slotMap
      ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩ : SSet.{0}) :=
  SSet.Subcomplex.lift (signedArcToNew c) (by
    rintro L _ ⟨A, rfl⟩
    exact slotMap_signedArcToNew c A)

/-- **The turns with signs at their centres are those of the arcs.** -/
theorem signedArcToSlot_signedReading (hW : oneMaximum k ≤ maximaCurves k) :
    signedArcToSlot c ≫ (slotPart (isCentredStep_oneMaximum k).mem_of_simplicial
      (isCentredStep_oneMaximum k).slotMap ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩).ι ≫
        (isCentredStep_oneMaximum k).signedReading hW K = signedArcRead _ c false := by
  refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun A ↦ ?_
  let B : FramedArc (fun i ↦ (K.unop i).len) c false L.unop.len := A.1
  set z := (signedArcToNew c).app L A
  have hc : ∀ s : ExtSimplex L.unop.len,
      ((isCentredStep_oneMaximum k).centrePoint z s).1 = B.memberPoint 0 s := fun s ↦
    Subtype.ext (Prod.ext (congrArg (fun y ↦ euclid 0 (k + 1) ((0 : Fin 0 → ℝ), y))
      ((B.isNewPoint_toMarked_iff (fun s ↦ B.not_isMinimum_toMarked s) _).1
        ((isCentredStep_oneMaximum k).isNewPoint_centre z s))) rfl)
  refine ContinuousMap.ext fun (s : ExtSimplex L.unop.len) ↦
    Prod.ext (Subtype.ext (ContinuousMap.ext fun t ↦ ?_)) ?_
  · change tangentLift B.toMarked.toTangSimplex
      (((isCentredStep_oneMaximum k).centrePoint z s).1, t) = B.lift ((0, s), t)
    refine (B.tangentLift_toMarked _ t).trans (congrArg (fun q ↦ B.lift (q, t)) ?_)
    rw [hc s, B.timeOf_memberPoint]
  · have e : markPairing z.1 ((isCentredStep_oneMaximum k).centrePoint z s).1 = B.markValue s :=
      (congrArg (markPairing B.toMarked) (hc s)).trans (B.markPairing_memberPoint s)
    change markSign (σ := z.1) ⟨fun t ↦ ((isCentredStep_oneMaximum k).centrePoint z t).1, _⟩
      ((isCentredStep_oneMaximum k).markPairing_centrePoint_ne_zero hW z) s = B.sign A.2 s
    refine Bool.eq_iff_iff.2 ((markSign_eq_true_iff _ _ s).trans ?_)
    refine Iff.trans ?_ (B.sign_eq_true_iff A.2 s).symm
    exact (congrArg (0 < ·) e).to_iff

end TangleGeneral.Generation
