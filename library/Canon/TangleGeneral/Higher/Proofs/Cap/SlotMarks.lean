import Canon.TangleGeneral.Higher.Proofs.Cap.Step
import Canon.TangleGeneral.Higher.Proofs.Cap.TurnValue
import Canon.TangleGeneral.Higher.Proofs.Cap.Unmarked
import Canon.TangleGeneral.Higher.Proofs.Slots.Forgetting

/-!
# The tangles of the caps of a slot

Whether a marked tangle is a new family of the caps at a slot, and the turns read from it, depend
only on the tangle without its marks.  So forgetting the marks is a weak equivalence onto these
tangles, and reading the slot is a weak equivalence as soon as, after a weak equivalence onto the
tangles, these deform to the tangles of the cell.

## Main definitions

* `TangleGeneral.Higher.slotInclusion π t`: the new families of a slot among all marked tangles.

## Main results

* `TangleGeneral.Higher.exists_slotInclusion_eq`: a slot holds all that lies over its tangles.
* `TangleGeneral.Higher.isWeakEquivalence_capSlotReading`: the reading of a slot of caps.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord HigherTangle
open TangleGeneral.Continuous (Plane markedTangles markProj forgetValue forgetMarks simplexMembers
  isWeakEquivalence_fromPreimage_forgetValue)
open TangleGeneral.Generation (OffBoundary newPart slotPart cellWith HasOneExtremum)
open TangleGeneral.Labels (LabelledSimplex Labelled pathStart baseMap)
open TangleGeneral.Local (Sub)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- The bordism of a tangle without marks. -/
abbrev bordismOf (σ : ((Labelled (r := 0) (pathStart π)).obj K).obj L) :
    PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (K.unop i).len) L.unop.len :=
  LabelledSimplex.toPBordSimplex (σ : LabelledSimplex (r := 0) (pathStart π) _ _)

variable {z z' : ((markedTangles π (Mark k n)).obj K).obj L}
  (hzz : ((forgetValue π (Mark k n)).app K).app L z =
    ((forgetValue π (Mark k n)).app K).app L z')

/-- The bordism of a marked tangle. -/
abbrev markedBordism (σ : ((markedTangles π (Mark k n)).obj K).obj L) :
    PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (K.unop i).len) L.unop.len :=
  LabelledSimplex.toPBordSimplex
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) _ _)

include hzz in
/-- Tangles with the same unmarked tangle have the same bordism. -/
theorem markedBordism_congr : markedBordism z = markedBordism z' :=
  congrArg (fun σ : ((Labelled (r := 0) (pathStart π)).obj K).obj L ↦ bordismOf σ) hzz

include hzz in
/-- Tangles with the same unmarked tangle have the same horizontal points. -/
theorem isPoint_congr (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex L.unop.len) :
    (horizontalMarking (pathStart (markProj π (Mark k n)))).IsPoint z y s ↔
      (horizontalMarking (pathStart (markProj π (Mark k n)))).IsPoint z' y s :=
  iff_of_eq (congrArg (fun σ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (K.unop i).len)
      L.unop.len ↦ ((0 : Fin 0 → ℝ), y, s) ∈ σ.M ∧
      ∀ v ∈ verticalSpace σ.M ((0 : Fin 0 → ℝ), y, s), v.2 (Fin.last (k + n)) = 0)
    (markedBordism_congr hzz))

include hzz in
/-- They are new families of the caps together. -/
theorem mem_newPart_congr
    (h : z ∈ (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial K).obj L) :
    z' ∈ (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial K).obj L := by
  refine ⟨⟨mem_markedSub_one_congr hzz h.1.1, fun s ↦ ?_⟩,
    fun hu ↦ h.2 fun y s hp ↦ hu y s ((isPoint_congr hzz y s).1 hp)⟩
  exact (congrArg (fun σ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (K.unop i).len)
    L.unop.len ↦ HasOneExtremum (k := k + n) 1
      ((Continuous.stableTuple σ).toFamily.member s)) (markedBordism_congr hzz)).mp (h.1.2 s)

include hzz in
/-- They lie in the same slot. -/
theorem slotMap_congr
    (hz : z ∈ (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial K).obj L)
    (hz' : z' ∈ (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial K).obj L) :
    ((isCentredStep_oneMinimumSub π).slotMap K).app L ⟨z, hz⟩ =
      ((isCentredStep_oneMinimumSub π).slotMap K).app L ⟨z', hz'⟩ := by
  let h := isCentredStep_oneMinimumSub (k := k) (n := n) π
  let u : (newPart h.mem_of_simplicial K : SSet.{0}).obj L := ⟨z, hz⟩
  let u' : (newPart h.mem_of_simplicial K : SSet.{0}).obj L := ⟨z', hz'⟩
  refine (h.exists_point u).elim fun p hp ↦ ?_
  have e₁ := h.slot_eq u hp
  have e₂ := h.slot_eq u' ((isPoint_congr (z := u.1) (z' := u'.1) hzz p.1 p.2).1 hp)
  show h.slot u = h.slot u'
  refine Subtype.ext (e₁.trans (Eq.trans ?_ e₂.symm))
  exact congrArg (fun σ : PBordSimplex 0 (n + 1) (k + (n + 1)) (fun i ↦ (K.unop i).len)
    L.unop.len ↦ Generation.slotAt σ.I p.2 p.1) (markedBordism_congr hzz)

variable (π) in
/-- The new families of a slot among the marked tangles. -/
abbrev slotInclusion (t : OffBoundary (cellIndex (k + (n + 1)) (k + (n + 1))) K) :
    (slotPart (isCentredStep_oneMinimumSub π).mem_of_simplicial
      (isCentredStep_oneMinimumSub π).slotMap t : SSet.{0}) ⟶
        (markedTangles π (Mark k n)).obj K :=
  (slotPart (isCentredStep_oneMinimumSub π).mem_of_simplicial
    (isCentredStep_oneMinimumSub π).slotMap t).ι ≫
      (newPart (isCentredStep_oneMinimumSub π).mem_of_simplicial K).ι

/-- The inclusion of a slot is injective. -/
theorem slotInclusion_injective (t : OffBoundary (cellIndex (k + (n + 1)) (k + (n + 1))) K)
    (L : SimplexCategoryᵒᵖ) : Function.Injective ((slotInclusion π t).app L) :=
  fun _ _ e ↦ Subtype.ext (Subtype.ext e)

/-- **A slot holds all that lies over its tangles.** -/
theorem exists_slotInclusion_eq (t : OffBoundary (cellIndex (k + (n + 1)) (k + (n + 1))) K)
    (x : ((markedTangles π (Mark k n)).obj K).obj L)
    (u : (slotPart (isCentredStep_oneMinimumSub π).mem_of_simplicial
      (isCentredStep_oneMinimumSub π).slotMap t : SSet.{0}).obj L)
    (h : ((forgetValue π (Mark k n)).app K).app L x =
      ((forgetValue π (Mark k n)).app K).app L u.1.1) :
    ∃ u', (slotInclusion π t).app L u' = x :=
  ⟨⟨⟨x, mem_newPart_congr h.symm u.1.2⟩,
    (slotMap_congr h.symm u.1.2 (mem_newPart_congr h.symm u.1.2)).symm.trans u.2⟩, rfl⟩

/-- Forgetting the marks is a weak equivalence over every subcomplex of the tangles. -/
theorem isWeakEquivalence_fromPreimage_marks [ContractibleSpace (Mark k n)]
    (T : SSet.Subcomplex ((Labelled (r := 0) (pathStart π)).obj K)) :
    Canon.IsWeakEquivalence (T.fromPreimage ((forgetValue π (Mark k n)).app K)) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_fromPreimage_forgetValue T)

/-- Turns at horizontal points only depend on the framed tangle. -/
theorem capTurnAt_congr {l : ℕ} {J : Fin (k + (n + 1)) → ℕ}
    {σ σ' : TangSimplex 0 k (n + 1) J l} (e : σ = σ') {p : HorizontalPoint σ}
    {p' : HorizontalPoint σ'} (hp : p.1.1 = p'.1.1) : capTurnAt σ p = capTurnAt σ' p' := by
  subst e
  exact congrArg _ (Subtype.ext (Subtype.ext hp))

/-- **Forgetting keeps the turns at the centres.** -/
theorem reading_congr
    {z z' : ((markedTangles (baseMap 0 k (n + 1)) (Mark k n)).obj K).obj L}
    (hzz : ((forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K).app L z =
      ((forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K).app L z')
    (hz : z ∈ (newPart (isCentredStep_oneMinimumSub _).mem_of_simplicial K).obj L)
    (hz' : z' ∈ (newPart (isCentredStep_oneMinimumSub _).mem_of_simplicial K).obj L) :
    ((isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).reading (capTurnValue k n) K).app L
        ⟨z, hz⟩ =
      ((isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).reading (capTurnValue k n) K).app L
        ⟨z', hz'⟩ := by
  let h := isCentredStep_oneMinimumSub (k := k) (n := n) (baseMap 0 k (n + 1))
  refine ContinuousMap.ext fun s ↦ capTurnAt_congr
    (congrArg (fun σ ↦ ((Labels.toTang 0 k (n + 1)).app K).app L σ) hzz) ?_
  refine Prod.ext (congrArg (fun y ↦ euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), y)) ?_) rfl
  exact (h.isPoint_iff_centre ⟨z', hz'⟩ _ s).1
    ((isPoint_congr hzz _ s).1 (h.isPoint_centre ⟨z, hz⟩ s))

variable (v : Mark k n)

/-- The map of the cell of caps, in the dimensions of the marked tangles. -/
def capCellMap :
    HigherCat.representable.{0} (cellIndex (k + (n + 1)) (k + (n + 1))) ⋙
      tensorRight (smoothFrameSet k n : SSet.{0}) ⟶
        markedTangles (baseMap 0 k (n + 1)) (Mark k n) :=
  capMap v

/-- The cell of caps is marked. -/
theorem capCellMap_not_mem_unmarked (L : SimplexCategoryᵒᵖ)
    (u : (smoothFrameSet k n : SSet.{0}).obj L) :
    ¬ (markedHorizontal k n).unmarked.Mem
      (((capCellMap v).app (op (cellIndex (k + (n + 1)) (k + (n + 1))))).app L
        (ULift.up (𝟙 _), u)) :=
  capMap_not_mem_unmarked v L u

variable (hφ : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : ((HigherCat.representable.{0} (cellIndex (k + (n + 1)) (k + (n + 1))) ⋙
    tensorRight (smoothFrameSet k n : SSet.{0})).obj K).obj L),
      (oneMinimumSub (baseMap 0 k (n + 1))).Mem (((capCellMap v).app K).app L z))

/-- The families of the cell in a slot of caps. -/
def capSlotCell (t : OffBoundary (cellIndex (k + (n + 1)) (k + (n + 1))) K) :
    (smoothFrameSet k n : SSet.{0}) ⟶ (slotPart (isCentredStep_oneMinimumSub (k := k) (n := n)
        (baseMap 0 k (n + 1))).mem_of_simplicial
      (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).slotMap t : SSet.{0}) :=
  (isCentredStep_oneMinimumSub _).slotCell (capCellMap v) hφ (capCellMap_not_mem_unmarked v) t

/-- They are read as the cell. -/
theorem capSlotCell_reading (t : OffBoundary (cellIndex (k + (n + 1)) (k + (n + 1))) K) :
    capSlotCell v hφ t ≫ (slotPart (isCentredStep_oneMinimumSub _).mem_of_simplicial
      (isCentredStep_oneMinimumSub _).slotMap t).ι ≫
        (isCentredStep_oneMinimumSub _).reading (capTurnValue k n) K =
      (isCentredStep_oneMinimumSub _).cellReading (capTurnValue k n) (capCellMap v) hφ
        (capCellMap_not_mem_unmarked v) :=
  (isCentredStep_oneMinimumSub (baseMap 0 k (n + 1))).slotCell_reading (capCellMap v) hφ
    (capCellMap_not_mem_unmarked v) (capTurnValue k n) t

/-- **Reading a slot of caps is a weak equivalence** when, after a weak equivalence onto the
tangles of the slot, these deform to the tangles of the cell. -/
theorem isWeakEquivalence_capSlotReading [ContractibleSpace (Mark k n)]
    (t : OffBoundary (cellIndex (k + (n + 1)) (k + (n + 1))) K) {Z : SSet.{0}}
    {p : Z ⟶ (SSet.Subcomplex.range (slotInclusion (baseMap 0 k (n + 1)) t ≫
      (forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K) : SSet.{0})}
    (q : Z ⟶ (smoothFrameSet k n : SSet.{0})) (hp : Canon.IsWeakEquivalence p)
    (hq : HomotopyClass.mk (q ≫ capSlotCell v hφ t ≫
      SSet.Subcomplex.toRange (slotInclusion _ t ≫
        (forgetValue (baseMap 0 k (n + 1)) (Mark k n)).app K)) = HomotopyClass.mk p) :
    Canon.IsWeakEquivalence ((slotPart (isCentredStep_oneMinimumSub _).mem_of_simplicial
      (isCentredStep_oneMinimumSub _).slotMap t).ι ≫
        (isCentredStep_oneMinimumSub _).reading (capTurnValue k n) K) := by
  refine isWeakEquivalence_of_forgetting (slotInclusion_injective t)
    (fun _ x u ↦ exists_slotInclusion_eq t x u) isWeakEquivalence_fromPreimage_marks
    (i := (Continuous.insertValue (baseMap 0 k (n + 1)) v).app K)
    (fun L x ↦ congrArg (fun F ↦ (F.app K).app L x)
      (Continuous.insertValue_forgetValue (π := baseMap 0 k (n + 1)) v))
    (fun L u u' h ↦ reading_congr h u.1.2 u'.1.2) ?_ hp hq
  rw [capSlotCell_reading v hφ t]
  exact isWeakEquivalence_cellReading_capMap v (isCentredStep_oneMinimumSub _) hφ

end TangleGeneral.Higher
