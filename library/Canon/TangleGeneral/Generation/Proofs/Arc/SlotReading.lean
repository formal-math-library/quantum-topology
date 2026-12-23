import Canon.TangleGeneral.Generation.Proofs.Arc.Assemble
import Canon.TangleGeneral.Generation.Proofs.Arc.Reading
import Canon.TangleGeneral.Generation.Proofs.Arc.SlotSign
import Canon.TangleGeneral.Generation.Proofs.Arc.ToSlot
import Canon.TangleGeneral.Generation.Proofs.Arc.Unique

/-!
# Reading a slot of minima as turns

A new family with one minimum in each member is a centred arc in the gaps of its slot, hence the
family of a framed arc.  So the framed arcs are the new families of the slot, and reading them at
their centres is a weak equivalence onto the turns.

## Main results

* `TangleGeneral.Generation.exists_toMarked_eq_minimum`: the new families are those of arcs.
* `TangleGeneral.Generation.isIso_arcToSlot`: arcs are the families of the slot.
* `TangleGeneral.Generation.isWeakEquivalence_slotReading`: the reading of each slot.
-/

open CategoryTheory Simplicial Opposite Function HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}

/-- **A new family with one minimum in each member, in the slot of gaps, is that of a framed
arc** with these gaps. -/
theorem exists_toMarked_eq_minimum (c : ∀ i, Fin (K.unop i).len) {L : SimplexCategoryᵒᵖ}
    (z : (newPart (isCentredStep_oneMinimum k).mem_of_simplicial K : SSet.{0}).obj L)
    (ht : ((isCentredStep_oneMinimum k).slot z).1 = gapSlot c) :
    ∃ A : FramedArc (fun i ↦ (K.unop i).len) c true L.unop.len, A.toMarked = z.1 :=
  ((isCentredStep_oneMinimum k).isCentredArc c z (z.2.1.2.resolve_left z.2.2).2 ht
    ).exists_toMarked_eq (sideSign_mul_heightDeriv_pos_minimum z)

/-- **The framed arcs are the families of the slot of their gaps.** -/
theorem isIso_arcToSlot (c : ∀ i, Fin (K.unop i).len) : IsIso (arcToSlot c) := by
  have : ∀ L, IsIso ((arcToSlot c).app L) := fun L ↦ (isIso_iff_bijective _).2
    ⟨fun A B e ↦ FramedArc.toMarked_injective (congrArg (fun z ↦ z.1.1) e), fun z ↦ by
      obtain ⟨A, hA⟩ := exists_toMarked_eq_minimum c z.1 (congrArg Subtype.val z.2)
      exact ⟨A, Subtype.ext (Subtype.ext hA)⟩⟩
  exact NatIso.isIso_of_isIso_app (arcToSlot c)

/-- So they are weakly equivalent to them. -/
theorem isWeakEquivalence_arcToSlot (c : ∀ i, Fin (K.unop i).len) :
    Canon.IsWeakEquivalence (arcToSlot c) :=
  @Canon.IsWeakEquivalence.of_isIso _ _ _ (isIso_arcToSlot c)

/-- **The turns at the centres of each slot are all turns up to weak equivalence.** -/
theorem isWeakEquivalence_slotReading
    (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K) :
    Canon.IsWeakEquivalence ((slotPart (isCentredStep_oneMinimum k).mem_of_simplicial
      (isCentredStep_oneMinimum k).slotMap t).ι ≫
        (isCentredStep_oneMinimum k).turnReading K) := by
  obtain ⟨c, hc⟩ := exists_gapSlot t
  obtain rfl : t = ⟨gapSlot c, not_isOnBoundary_gapSlot c⟩ := Subtype.ext hc
  refine (Canon.IsWeakEquivalence.comp_iff_right (isWeakEquivalence_arcToSlot c)).1 ?_
  rw [arcToSlot_turnReading]
  exact isWeakEquivalence_arcRead _ c true

end TangleGeneral.Generation
