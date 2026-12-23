import Canon.TangleGeneral.Generation.Proofs.PathSlots
import Canon.TangleGeneral.Higher.Proofs.Birth.ChainRestrict
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLeg
import Canon.TangleGeneral.Higher.Proofs.Slots.CentredStep

/-!
# The slots of the new middle families of a part

The new families at the middle of a centred step which lie in a part of the tangles lie over the
slots off the boundary.  This is the map which tells the slot.

## Main definitions

* `TangleGeneral.Higher.IsCentredStep.middleSlot`: the slot of such a family.
-/

open CategoryTheory Simplicial Opposite HigherCat
open TangleGeneral.Generation (OffBoundary newPart partSlot)

noncomputable section

namespace TangleGeneral.Higher

namespace IsCentredStep

variable {N : ℕ} {F : Local.Diagram N} {M : PointMarking F} {U : Local.Sub F}
  (h : IsCentredStep M U) {K : (Fin N → SimplexCategory)ᵒᵖ} (Z : (F.obj K).Subcomplex)

/-- The slot of the new middle families of a part. -/
abbrev middleSlot :
    ((Z ⊓ newPart h.mem_of_simplicial K : (F.obj K).Subcomplex) : SSet.{0}) ⟶
      Canon.discreteSSet (OffBoundary (HigherCat.cellIndex N N) K) :=
  SSet.Subcomplex.homOfLE
    (show Z ⊓ newPart h.mem_of_simplicial K ≤ newPart h.mem_of_simplicial K from inf_le_right) ≫
      h.slotMap K

end IsCentredStep

end TangleGeneral.Higher
