import Canon.TangleGeneral.Generation.Proofs.Attached
import Canon.TangleGeneral.Generation.Proofs.Sides

/-!
# Steps with one marked point in each member, in any number of directions

Let the families of a diagram carry intervals and marked points which lie in the box between the
intervals, as do the critical points of the last time of tangles.  The families without marked
points are a subdiagram.  A larger class in which every other family has one marked point in each
member, continuously in the parameter, splits over the slots of these points, so it attaches the
cell with parameters as soon as the new families of each slot are read by weak equivalences.

## Main definitions

* `TangleGeneral.Higher.PointMarking F`: intervals and marked points of the families.
* `TangleGeneral.Higher.PointMarking.unmarked`: the families without marked points.
* `TangleGeneral.Higher.IsCentredStep M W`: one marked point in each member of a new family.

## Main results

* `TangleGeneral.Higher.IsCentredStep.isAttached`: such a step attaches the cell.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (IsBetween slotAt slotAt_cell slotAt_reindex mem_boxFamily_reindex_iff
  slotAt_not_isOnBoundary slotAt_eq_of_continuous OffBoundary IsOnBoundary newPart slotPart
  attachingMap IsAttached isAttached_of_reading)

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ}

/-- **Intervals and marked points of the families of a diagram**: marked points lie in the box,
between the intervals, pull back, and are kept by selected intervals exactly in their box. -/
structure PointMarking (F : Diagram N) where
  /-- The intervals of a family. -/
  intervals : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    (F.obj K).obj L → ∀ i, IntSimplex (K.unop i).len L.unop.len
  /-- A point is marked in the member at a parameter. -/
  IsPoint : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    (F.obj K).obj L → (Fin N → ℝ) → ExtSimplex L.unop.len → Prop
  /-- Marked points lie in the box. -/
  mem_box : ∀ {K L} {z : (F.obj K).obj L} {y s},
    IsPoint z y s → (y, s) ∈ boxFamily (intervals z)
  /-- They lie outside the intervals. -/
  isBetween : ∀ {K L} {z : (F.obj K).obj L} {y s},
    IsPoint z y s → ∀ i, IsBetween (intervals z i) s (y i)
  /-- The intervals pull back. -/
  intervals_map : ∀ {K} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (F.obj K).obj L),
    intervals ((F.obj K).map f z) = fun i ↦ (intervals z i).spatial f.unop.toOrderHom
  /-- The marked points pull back. -/
  isPoint_map : ∀ {K} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (F.obj K).obj L) (y s),
    IsPoint ((F.obj K).map f z) y s ↔ IsPoint z y (ExtSimplex.map f.unop.toOrderHom s)
  /-- The intervals are selected. -/
  intervals_app : ∀ {K K'} (g : K ⟶ K') {L} (z : (F.obj K).obj L),
    intervals ((F.map g).app L z) = fun i ↦ (intervals z i).reindex (g.unop i).toOrderHom
  /-- The marked points of a selection are those in its box. -/
  isPoint_app : ∀ {K K'} (g : K ⟶ K') {L} (z : (F.obj K).obj L) (y s),
    IsPoint ((F.map g).app L z) y s ↔
      (y, s) ∈ boxFamily (fun i ↦ (intervals z i).reindex (g.unop i).toOrderHom) ∧ IsPoint z y s

namespace PointMarking

variable {F : Diagram N} (M : PointMarking F)

/-- The families without marked points. -/
def unmarked : Sub F :=
  Sub.ofMem (fun z ↦ ∀ y s, ¬ M.IsPoint z y s)
    (fun f z h y s hp ↦ h y _ ((M.isPoint_map f z y s).1 hp))
    fun g _ z h y s hp ↦ h y s ((M.isPoint_app g z y s).1 hp).2

/-- A family which is not unmarked has a marked point. -/
theorem exists_isPoint {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    {z : (F.obj K).obj L} (h : ¬ M.unmarked.Mem z) : ∃ y s, M.IsPoint z y s := by
  simpa [unmarked, Sub.ofMem, Sub.Mem] using h

end PointMarking

/-- **A class over the unmarked families in which a new family has one marked point in each
member**, continuously in the parameter. -/
structure IsCentredStep {F : Diagram N} (M : PointMarking F) (W : Sub F) : Prop where
  /-- The unmarked families are in the class. -/
  le : M.unmarked ≤ W
  /-- In a family with a marked point each member has one, continuously. -/
  exists_centre : ∀ {K L} (z : (F.obj K).obj L) (y s), W.Mem z → M.IsPoint z y s →
    ∃ c : ExtSimplex L.unop.len → Fin N → ℝ, Continuous c ∧
      ∀ y' s', M.IsPoint z y' s' ↔ y' = c s'

namespace IsCentredStep

variable {F : Diagram N} {M : PointMarking F} {W : Sub F} (h : IsCentredStep M W)
  {K : (Fin N → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}

include h

/-- A family is unmarked as soon as one of its faces is. -/
theorem mem_of_simplicial (f : L ⟶ L') (z : (F.obj K).obj L) (hz : W.Mem z)
    (hf : M.unmarked.Mem ((F.obj K).map f z)) : M.unmarked.Mem z := by
  intro y s hp
  obtain ⟨c, -, hc⟩ := h.exists_centre z y s hz hp
  exact hf _ (ExtSimplex.vertex 0) ((M.isPoint_map f z _ _).2 ((hc _ _).2 rfl))

/-- The slots of the marked points of a family agree. -/
theorem slotAt_eq {z : (F.obj K).obj L} (hz : W.Mem z) {y y' : Fin N → ℝ}
    {s s' : ExtSimplex L.unop.len} (hy : M.IsPoint z y s) (hy' : M.IsPoint z y' s') :
    slotAt (M.intervals z) s y = slotAt (M.intervals z) s' y' := by
  obtain ⟨c, hcont, hc⟩ := h.exists_centre z y s hz hy
  rw [(hc y s).1 hy, (hc y' s').1 hy']
  exact slotAt_eq_of_continuous hcont (fun t ↦ M.isBetween ((hc (c t) t).2 rfl)) s s'

/-- A new family has a marked point. -/
theorem exists_point (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    ∃ p : (Fin N → ℝ) × ExtSimplex L.unop.len, M.IsPoint z.1 p.1 p.2 :=
  let ⟨y, s, hp⟩ := M.exists_isPoint z.2.2
  ⟨(y, s), hp⟩

/-- The slot of a new family, that of its marked points. -/
def slot (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    OffBoundary (HigherCat.cellIndex N N) K :=
  ⟨slotAt (M.intervals z.1) (h.exists_point z).choose.2 (h.exists_point z).choose.1,
    slotAt_not_isOnBoundary (M.isBetween (h.exists_point z).choose_spec)
      (M.mem_box (h.exists_point z).choose_spec)⟩

/-- The slot of a new family is the slot of each marked point. -/
theorem slot_eq (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) {y : Fin N → ℝ}
    {s : ExtSimplex L.unop.len} (hy : M.IsPoint z.1 y s) :
    (h.slot z).1 = slotAt (M.intervals z.1) s y :=
  h.slotAt_eq z.2.1 (h.exists_point z).choose_spec hy

/-- **The slots of the new families at a multi-index.** -/
def slotMap (K : (Fin N → SimplexCategory)ᵒᵖ) :
    (newPart h.mem_of_simplicial K : SSet.{0}) ⟶
      Canon.discreteSSet (OffBoundary (HigherCat.cellIndex N N) K) where
  app L := ↾fun z ↦ h.slot z
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| by
    obtain ⟨⟨y, s⟩, hp⟩ := h.exists_point ((newPart h.mem_of_simplicial K : SSet.{0}).map f z)
    refine (h.slot_eq _ hp).trans ?_
    refine Eq.trans ?_ (h.slot_eq z ((M.isPoint_map f z.1 y s).1 hp)).symm
    change slotAt (M.intervals ((F.obj K).map f z.1)) s y = _
    rw [M.intervals_map]
    rfl

omit h in
/-- An image of a map of the cell is the selection of intervals in the family at the cell. -/
theorem app_eq_map_id {S : SSet.{0}}
    (φ : HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S ⟶ F)
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L) :
    (φ.app K).app L z = (F.map (z.1.down.op : op _ ⟶ K)).app L
      ((φ.app (op (HigherCat.cellIndex N N))).app L (ULift.up (𝟙 _), z.2)) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.naturality (z.1.down.op : op _ ⟶ K)) L)
      ((ULift.up (𝟙 _), z.2) : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙
        tensorRight S).obj (op (HigherCat.cellIndex N N))).obj L))
  exact congrArg ((φ.app K).app L) (Prod.ext (ULift.ext _ _ (Category.comp_id _).symm) rfl)

variable {S : SSet.{0}}
  (φ : HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S ⟶ F)
  (hφ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L),
      W.Mem ((φ.app K).app L z))
  (hcell : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), ¬ M.unmarked.Mem
    ((φ.app (op (HigherCat.cellIndex N N))).app L (ULift.up (𝟙 _), u)))

omit h hφ in
include hcell in
/-- An image of the cell is unmarked exactly along the boundary. -/
theorem mem_unmarked_app_iff
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L) :
    M.unmarked.Mem ((φ.app K).app L z) ↔
      IsOnBoundary (HigherCat.cellIndex N N) z.1.down := by
  rw [app_eq_map_id φ z]
  set σ := (φ.app (op (HigherCat.cellIndex N N))).app L (ULift.up (𝟙 _), z.2)
  set g : op _ ⟶ K := z.1.down.op
  have key : ∀ y s, M.IsPoint σ y s →
      ((y, s) ∈ boxFamily (fun i ↦ (M.intervals σ i).reindex (g.unop i).toOrderHom) ↔
        ¬ IsOnBoundary (HigherCat.cellIndex N N) z.1.down) := fun y s hp ↦ by
    rw [mem_boxFamily_reindex_iff (M.isBetween hp),
      slotAt_cell (M.isBetween hp) (M.mem_box hp), Category.comp_id]
    rfl
  refine ⟨fun hold ↦ not_not.1 fun hg ↦ ?_, fun hg y s hp ↦ ?_⟩
  · obtain ⟨y, s, hp⟩ := M.exists_isPoint (hcell L z.2)
    exact hold y s ((M.isPoint_app g σ y s).2 ⟨(key y s hp).2 hg, hp⟩)
  · obtain ⟨hb, hσ⟩ := (M.isPoint_app g σ y s).1 hp
    exact (key y s hσ).1 hb hg

/-- The slot of an image of the cell is the map. -/
theorem slotMap_app
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L)
    (hz : (φ.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L) :
    ((h.slotMap K).app L ⟨_, hz⟩ : OffBoundary (HigherCat.cellIndex N N) K).1 = z.1.down := by
  revert hz
  rw [app_eq_map_id φ z]
  intro hz
  obtain ⟨⟨y, s⟩, hp⟩ := h.exists_point ⟨_, hz⟩
  obtain ⟨-, hσ⟩ := (M.isPoint_app _ _ y s).1 hp
  refine (h.slot_eq ⟨_, hz⟩ hp).trans ?_
  rw [M.intervals_app, slotAt_reindex, slotAt_cell (M.isBetween hσ) (M.mem_box hσ),
    Category.comp_id]
  rfl

include hφ hcell in
/-- **A centred step attaches its cell** when the new families of each slot are read by weak
equivalences and the cell by one. -/
theorem isAttached {R : SSet.{0}} (ρ : S ⟶ R) (hρ : Canon.IsWeakEquivalence ρ)
    (r : ∀ K, (newPart h.mem_of_simplicial K : SSet.{0}) ⟶ R)
    (hr : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (t : OffBoundary (HigherCat.cellIndex N N) K),
      Canon.IsWeakEquivalence ((slotPart h.mem_of_simplicial h.slotMap t).ι ≫ r K))
    (hcellRead : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L)
      (hz : (φ.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L),
        (r K).app L ⟨_, hz⟩ = ρ.app L z.2) :
    IsAttached
      (Functor.whiskerRight (HigherCat.representableBoundaryι (HigherCat.cellIndex N N))
        (tensorRight S))
      (attachingMap φ (mem_unmarked_app_iff (M := M) φ hcell))
      (Sub.lift φ W hφ) (Sub.homOfLE h.le) :=
  isAttached_of_reading h.mem_of_simplicial h.slotMap φ hφ
    (mem_unmarked_app_iff (M := M) φ hcell)
    (fun _ _ z hz ↦ h.slotMap_app φ z hz) h.le ρ hρ r hr hcellRead

end IsCentredStep

end TangleGeneral.Higher
