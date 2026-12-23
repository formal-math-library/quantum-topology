import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.TangleGeneral.Generation.Proofs.PathSlots
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLeg

/-!
# The models of a part at its slots

A cell with parameters which reaches a part exactly off its boundary, with the slot of the cell,
gives the models of the part in each slot, read as the parameters.

## Main definitions

* `TangleGeneral.Higher.slotModel`: the members of a cell in a slot of a part.

## Main results

* `TangleGeneral.Higher.slotModel_reading`: they are read as the parameters.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open TangleGeneral.Generation (OffBoundary IsOnBoundary partSlot partLeg)

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {F : Local.Diagram N} {a : Fin N → SimplexCategory} {T : SSet.{0}}
  (φ : HigherCat.representable.{0} a ⋙ tensorRight T ⟶ F)
  {K : (Fin N → SimplexCategory)ᵒᵖ} {E : (F.obj K).Subcomplex}
  (hmem : ∀ {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l),
      (φ.app K).app l z ∈ E.obj l ↔ ¬ IsOnBoundary a z.1.down)
  (q : (E : SSet.{0}) ⟶ Canon.discreteSSet (OffBoundary a K))
  (hq : ∀ (l : SimplexCategoryᵒᵖ)
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l)
    (h : (φ.app K).app l z ∈ E.obj l),
      (q.app l ⟨_, h⟩ : OffBoundary a K).1 = z.1.down)

/-- **The members of a cell in a slot of a part.** -/
def slotModel (t : OffBoundary a K) : T ⟶ (partSlot q t : SSet.{0}) :=
  (SSet.Subcomplex.topIso T).inv ≫
    partLeg φ ⊤ q (fun z ↦ (hmem z).trans ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩) hq t

/-- **They are read as the parameters.** -/
theorem slotModel_reading {R : SSet.{0}} (r : (E : SSet.{0}) ⟶ R) (ρ : T ⟶ R)
    (hread : ∀ (l : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l)
      (h : (φ.app K).app l z ∈ E.obj l), r.app l ⟨_, h⟩ = ρ.app l z.2) (t : OffBoundary a K) :
    slotModel φ hmem q hq t ≫ (partSlot q t).ι ≫ r = ρ :=
  SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ hread l (ULift.up t.1, s) _

end TangleGeneral.Higher

end
