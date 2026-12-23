import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.TangleGeneral.Higher.Proofs.Slots.Reading

/-!
# When the values of a slot are weakly equivalent to all

The families of the cell at a slot are new families of that slot and read as the cell does.  So
when they are reached from all new families of the slot by a homotopy, after a weak equivalence
onto these, reading the slot is a weak equivalence as soon as reading the cell is one.

## Main definitions

* `TangleGeneral.Higher.IsCentredStep.slotCell`: the families of the cell at a slot.

## Main results

* `TangleGeneral.Higher.isWeakEquivalence_of_section`: a map with a section up to homotopy.
* `TangleGeneral.Higher.IsCentredStep.isWeakEquivalence_slotReading`: the reading of a slot.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (OffBoundary newPart slotPart)

noncomputable section

namespace TangleGeneral.Higher

/-- **A map with a section up to homotopy.** When `m ≫ r` and `p` are weak equivalences and `p` is
homotopic to a map through `m`, also `r` is a weak equivalence. -/
theorem isWeakEquivalence_of_section {S X R Y : SSet.{0}} {r : S ⟶ R} {m : Y ⟶ S} {p : X ⟶ S}
    {q : X ⟶ Y} (hρ : Canon.IsWeakEquivalence (m ≫ r)) (hp : Canon.IsWeakEquivalence p)
    (hq : HomotopyClass.mk (q ≫ m) = HomotopyClass.mk p) : Canon.IsWeakEquivalence r := by
  rw [HigherCat.Bridge.isWeakEquivalence_iff] at hρ hp ⊢
  intro W _
  have hm : Function.Injective (HomotopyClass.precomp m W) := fun a b h ↦ (hp W).1 <| by
    rw [← HomotopyClass.precomp_eq_of_mk_eq hq, HomotopyClass.precomp_comp, Function.comp_apply,
      Function.comp_apply, h]
  have hρ' := hρ W
  rw [HomotopyClass.precomp_comp] at hρ'
  exact ⟨hρ'.1.of_comp, fun a ↦ (hρ'.2 (HomotopyClass.precomp m W a)).imp fun _ h ↦ hm h⟩

variable {N : ℕ} {F : Diagram N} {M : PointMarking F} {W : Sub F}

namespace IsCentredStep

variable (h : IsCentredStep M W) {S : SSet.{0}}
  (φ : HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S ⟶ F)
  (hφ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L),
      W.Mem ((φ.app K).app L z))
  (hcell : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), ¬ M.unmarked.Mem
    ((φ.app (op (HigherCat.cellIndex N N))).app L (ULift.up (𝟙 _), u)))
  {K : (Fin N → SimplexCategory)ᵒᵖ}

include hφ hcell in
/-- An image of the cell off the boundary is a new family. -/
theorem app_mem_newPart (t : OffBoundary (HigherCat.cellIndex N N) K) {L : SimplexCategoryᵒᵖ}
    (u : S.obj L) :
    (φ.app K).app L (ULift.up t.1, u) ∈ (newPart h.mem_of_simplicial K).obj L :=
  ⟨hφ _, fun hu ↦ t.2 ((mem_unmarked_app_iff φ hcell (ULift.up t.1, u)).1 hu)⟩

/-- **The families of the cell at a slot.** -/
def slotCell (t : OffBoundary (HigherCat.cellIndex N N) K) :
    S ⟶ (slotPart h.mem_of_simplicial h.slotMap t : SSet.{0}) where
  app _ := ↾fun u ↦ ⟨⟨_, h.app_mem_newPart φ hφ hcell t u⟩,
    Subtype.ext (h.slotMap_app φ (ULift.up t.1, u) _)⟩
  naturality L _ f := ConcreteCategory.hom_ext _ _ fun u ↦ Subtype.ext (Subtype.ext
    (NatTrans.naturality_apply (φ.app K) f
      ((ULift.up t.1, u) : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙
        tensorRight S).obj K).obj L)))

variable {R : Type} [TopologicalSpace R] (v : M.PointValue R)

/-- They are read as the cell. -/
theorem slotCell_reading (t : OffBoundary (HigherCat.cellIndex N N) K) :
    h.slotCell φ hφ hcell t ≫ (slotPart h.mem_of_simplicial h.slotMap t).ι ≫ h.reading v K =
      h.cellReading v φ hφ hcell :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun u ↦
    h.reading_app_cell v φ hφ hcell (ULift.up t.1, u) _

/-- **Reading a slot is a weak equivalence** when reading the cell is one and, after a weak
equivalence onto the families of the slot, these deform to families of the cell. -/
theorem isWeakEquivalence_slotReading (t : OffBoundary (HigherCat.cellIndex N N) K)
    (hρ : Canon.IsWeakEquivalence (h.cellReading v φ hφ hcell)) {X : SSet.{0}}
    {p : X ⟶ (slotPart h.mem_of_simplicial h.slotMap t : SSet.{0})} (q : X ⟶ S)
    (hp : Canon.IsWeakEquivalence p)
    (hq : HomotopyClass.mk (q ≫ h.slotCell φ hφ hcell t) = HomotopyClass.mk p) :
    Canon.IsWeakEquivalence
      ((slotPart h.mem_of_simplicial h.slotMap t).ι ≫ h.reading v K) := by
  refine isWeakEquivalence_of_section ?_ hp hq
  rwa [h.slotCell_reading φ hφ hcell v t]

end IsCentredStep

end TangleGeneral.Higher
