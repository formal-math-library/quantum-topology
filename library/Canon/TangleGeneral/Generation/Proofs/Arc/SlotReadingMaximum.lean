import Canon.TangleGeneral.Generation.Proofs.Arc.ToSlotMaximum
import Canon.TangleGeneral.Generation.Proofs.Arc.Unique

/-!
# Reading a slot of maxima as turns with signs

When every new family of a slot of the step to the maxima is the family of a downward framed arc,
these arcs are the ones with marks nonzero at the extrema, so that reading the families at their
centres is a weak equivalence onto the turns with signs.

## Main results

* `TangleGeneral.Generation.isWeakEquivalence_signedArcToSlot`: arcs are the families of the slot.
* `TangleGeneral.Generation.isWeakEquivalence_slotSignedReading`: the reading of each slot.
-/

open CategoryTheory Simplicial Opposite Function HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}

/-- Every new family with one maximum in each member, in the slot of gaps, is that of a downward
framed arc with these gaps. -/
def HasDownArcs (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) : Prop :=
  ∀ (c : ∀ i, Fin (K.unop i).len) (L : SimplexCategoryᵒᵖ)
    (z : (newPart (isCentredStep_oneMaximum k).mem_of_simplicial K : SSet.{0}).obj L),
    ((isCentredStep_oneMaximum k).slot z).1 = gapSlot c →
    ∃ A : FramedArc (fun i ↦ (K.unop i).len) c false L.unop.len, A.toMarked = z.1

/-- A downward arc whose family has only minima and marked maxima has a mark which does not vanish
on the direction at the extremum. -/
theorem FramedArc.markValue_ne_zero {l : ℕ} {kk : Fin (k + 1) → ℕ} {c : ∀ i, Fin (kk i)}
    (A : FramedArc kk c false l) (h : A.toMarked.HasPoints extremumPoint) (s : ExtSimplex l) :
    A.markValue s ≠ 0 := by
  rw [← A.markPairing_memberPoint s]
  exact ((h _ (A.coord_mem_toMarked 0 s) ((A.isHorizontal_toMarked_iff 0 s).2 rfl)).resolve_left
    fun hm ↦ A.not_isMinimum_toMarked s hm).markPairing_ne_zero _

/-- **The downward arcs with marks nonzero at the extrema are the families of the slot of their
gaps.** -/
theorem isWeakEquivalence_signedArcToSlot (hK : HasDownArcs K) (c : ∀ i, Fin (K.unop i).len) :
    Canon.IsWeakEquivalence (signedArcToSlot c) := by
  have : ∀ L, IsIso ((signedArcToSlot c).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun A B e ↦ Subtype.ext (FramedArc.toMarked_injective (congrArg (fun z ↦ z.1.1) e)),
      fun z ↦ by
        obtain ⟨A, hA⟩ := hK c L z.1 (congrArg Subtype.val z.2)
        have hQ : A.toMarked.HasPoints extremumPoint := hA ▸ z.1.2.1.1
        exact ⟨⟨A, A.markValue_ne_zero hQ⟩, Subtype.ext (Subtype.ext hA)⟩⟩
  have := NatIso.isIso_of_isIso_app (signedArcToSlot c)
  exact @Canon.IsWeakEquivalence.of_isIso _ _ _ this

/-- **The turns with signs at the centres of each slot are all of them up to weak equivalence.** -/
theorem isWeakEquivalence_slotSignedReading (hK : HasDownArcs K)
    (hW : oneMaximum k ≤ maximaCurves k)
    (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K) :
    Canon.IsWeakEquivalence ((slotPart (isCentredStep_oneMaximum k).mem_of_simplicial
      (isCentredStep_oneMaximum k).slotMap t).ι ≫
        (isCentredStep_oneMaximum k).signedReading hW K) := by
  obtain ⟨c, hc⟩ := exists_gapSlot t
  obtain rfl : t = ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩ := Subtype.ext hc
  refine (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_signedArcToSlot hK c)).1 ?_
  rw [signedArcToSlot_signedReading]
  exact isWeakEquivalence_signedArcRead _ c false

end TangleGeneral.Generation
