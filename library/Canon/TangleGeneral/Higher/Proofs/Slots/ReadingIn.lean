import Canon.TangleGeneral.Higher.Proofs.Slots.SlotEquivalence

/-!
# Readings with values in a subspace

A value at the marked points need not lie in a given subspace at the marked points of all
families.  When it does at those of the new families of a centred step, it reads these families
in the subspace, and the step attaches a cell as soon as these readings of the cell and of the
slots are weak equivalences.

## Main definitions

* `TangleGeneral.Higher.PointMarking.PointValue.restrict`: values at fewer marked points.
* `TangleGeneral.Higher.IsCentredStep.readingIn`, `cellReadingIn`: the readings in the subspace.

## Main results

* `TangleGeneral.Higher.IsCentredStep.readingIn_app_cell`: the reading of an image of the cell.
* `TangleGeneral.Higher.IsCentredStep.isWeakEquivalence_slotReadingIn`: the reading of a slot.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (OffBoundary newPart slotPart)

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {F : Diagram N} {M : PointMarking F} {R : Type} [TopologicalSpace R]

/-- **Values at fewer marked points.** -/
def PointMarking.PointValue.restrict (v : M.PointValue R) {M' : PointMarking F}
    (hM : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} (z : (F.obj K).obj L) (y s),
      M'.IsPoint z y s → M.IsPoint z y s) : M'.PointValue R where
  value z := (v.value z).comp ⟨fun q ↦ ⟨q.1, hM z _ _ q.2⟩, continuous_subtype_val.subtype_mk _⟩
  value_map f z y s h := v.value_map f z y s (hM _ y s h)
  value_app g _ z y s h := v.value_app g z y s (hM _ y s h)

namespace IsCentredStep

variable {W : Sub F} (h : IsCentredStep M W) {K : (Fin N → SimplexCategory)ᵒᵖ}
  (v : M.PointValue R) {A : Set R}
  (hA : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} (z : (F.obj K).obj L)
    (p : M.Point z), W.Mem z → v.value z p ∈ A)

/-- **The values at the centres in a subspace** which holds those at the marked points of the
class. -/
def readingIn (K : (Fin N → SimplexCategory)ᵒᵖ) :
    (newPart h.mem_of_simplicial K : SSet.{0}) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop A where
  app L := ↾fun z ↦ ⟨fun s ↦ ⟨v.value z.1 (h.centrePoint z s), hA z.1 _ z.2.1⟩,
    ((v.value z.1).continuous.comp (h.centrePoint z).continuous).subtype_mk _⟩
  naturality _ _ f := ConcreteCategory.hom_ext _ _ fun z ↦ ContinuousMap.ext fun s ↦ Subtype.ext
    (ContinuousMap.congr_fun (NatTrans.naturality_apply (h.reading v K) f z) s)

variable {S : SSet.{0}}
  (φ : HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S ⟶ F)
  (hφ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L),
      W.Mem ((φ.app K).app L z))
  (hcell : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), ¬ M.unmarked.Mem
    ((φ.app (op (HigherCat.cellIndex N N))).app L (ULift.up (𝟙 _), u)))

/-- **The values in the members of the cell, in the subspace.** -/
def cellReadingIn : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop A :=
  h.cellMembers φ hφ hcell ≫ h.readingIn v hA (op (HigherCat.cellIndex N N))

/-- **An image of the cell is read by its value in the subspace.** -/
theorem readingIn_app_cell {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L)
    (hz : (φ.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L) :
    (h.readingIn v hA K).app L ⟨_, hz⟩ = (h.cellReadingIn v hA φ hφ hcell).app L z.2 :=
  ContinuousMap.ext fun s ↦ Subtype.ext
    (ContinuousMap.congr_fun (h.reading_app_cell v φ hφ hcell z hz) s)

/-- **The reading at a known marked point in the subspace** is the value there. -/
theorem cellReadingIn_apply {L : SimplexCategoryᵒᵖ} (u : S.obj L) {y : Fin N → ℝ}
    {s : ExtSimplex L.unop.len}
    (hy : M.IsPoint ((φ.app (op (HigherCat.cellIndex N N))).app L (ULift.up (𝟙 _), u)) y s) :
    ((show C(ExtSimplex L.unop.len, A) from
      (h.cellReadingIn v hA φ hφ hcell).app L u) s).1 = v.value _ ⟨(y, s), hy⟩ :=
  congrArg (v.value _) (Subtype.ext (Prod.ext
    ((IsCentredStep.isPoint_iff_centre h ((h.cellMembers φ hφ hcell).app L u) y s).1 hy).symm rfl))

/-- The families of the cell at a slot are read in the subspace as the cell. -/
theorem slotCell_readingIn (t : OffBoundary (HigherCat.cellIndex N N) K) :
    h.slotCell φ hφ hcell t ≫ (slotPart h.mem_of_simplicial h.slotMap t).ι ≫ h.readingIn v hA K =
      h.cellReadingIn v hA φ hφ hcell :=
  SSet.hom_ext fun _ ↦ ConcreteCategory.hom_ext _ _ fun u ↦
    h.readingIn_app_cell v hA φ hφ hcell (ULift.up t.1, u) _

/-- **Reading a slot in the subspace is a weak equivalence** when reading the cell is one and,
after a weak equivalence onto the families of the slot, these deform to families of the cell. -/
theorem isWeakEquivalence_slotReadingIn (t : OffBoundary (HigherCat.cellIndex N N) K)
    (hρ : Canon.IsWeakEquivalence (h.cellReadingIn v hA φ hφ hcell)) {Y : SSet.{0}}
    {p : Y ⟶ (slotPart h.mem_of_simplicial h.slotMap t : SSet.{0})} (q : Y ⟶ S)
    (hp : Canon.IsWeakEquivalence p)
    (hq : HomotopyClass.mk (q ≫ h.slotCell φ hφ hcell t) = HomotopyClass.mk p) :
    Canon.IsWeakEquivalence
      ((slotPart h.mem_of_simplicial h.slotMap t).ι ≫ h.readingIn v hA K) := by
  refine isWeakEquivalence_of_section ?_ hp hq
  rwa [h.slotCell_readingIn v hA φ hφ hcell t]

end IsCentredStep

end TangleGeneral.Higher

end
