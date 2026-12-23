import Canon.Lemmas.TangleGeneral.VertexHomotopy
import Canon.TangleGeneral.Higher.Proofs.Slots.SlotEquivalence
import Canon.TangleGeneral.Smoothing.Proofs.SmoothMargins

/-!
# Families as new families of a slot

A family of the class with a marked point in a slot is a new family of that slot, and the marked
points of a family of a slot lie in it.

## Main definitions

* `TangleGeneral.Higher.IsCentredStep.slotFamily`: a family as a new family of a slot.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (OffBoundary newPart slotPart slotAt)

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {F : Diagram N} {M : PointMarking F} {W : Sub F}

namespace IsCentredStep

variable (h : IsCentredStep M W) {K : (Fin N → SimplexCategory)ᵒᵖ}
  {t : OffBoundary (HigherCat.cellIndex N N) K} {L : SimplexCategoryᵒᵖ}

/-- The marked points of a family of a slot lie in the slot. -/
theorem slotAt_of_mem_slotPart (z : (slotPart h.mem_of_simplicial h.slotMap t : SSet.{0}).obj L)
    {y : Fin N → ℝ} {s : ExtSimplex L.unop.len} (hy : M.IsPoint z.1.1 y s) :
    slotAt (M.intervals z.1.1) s y = t.1 :=
  (h.slot_eq z.1 hy).symm.trans (congrArg Subtype.val z.2)

/-- **A family of the class with a marked point in a slot**, as a new family of the slot. -/
def slotFamily (z : (F.obj K).obj L) (hW : W.Mem z)
    (hp : ∃ y s, M.IsPoint z y s ∧ slotAt (M.intervals z) s y = t.1) :
    (slotPart h.mem_of_simplicial h.slotMap t : SSet.{0}).obj L :=
  ⟨⟨z, hW, fun hz ↦ hz _ _ hp.choose_spec.choose_spec.1⟩, Subtype.ext <| by
    obtain ⟨y, s, hy, hs⟩ := hp
    exact (h.slot_eq ⟨z, hW, fun hz ↦ hz y s hy⟩ hy).trans hs⟩

end IsCentredStep

end TangleGeneral.Higher
