import Canon.TangleGeneral.Generation.Proofs.Chart
import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration
import Canon.TangleGeneral.Generation.Proofs.Sides

/-!
# Steps with one new horizontal point in each member

Horizontal points of curves lie between the intervals in every direction, so their sides of the
intervals are a map into the cell off its boundary, the same at all parameters of a connected
family.  A class of marked curves in which a family that is not old has one new horizontal point
in each member, continuously, hence splits over these slots, and attaches the cell with parameters
as soon as the new families of each slot are read by weak equivalences.

## Main definitions

* `TangleGeneral.Generation.IsCentredStep`, `IsCentredStep.slotMap`: the steps and their slots.

## Main results

* `TangleGeneral.Generation.IsCentredStep.isAttached`: such a step attaches the cell.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub IsLocal)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-! ### New points -/

variable {kk kk' : Fin (k + 1) → ℕ} {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {l l' : ℕ}
  {P₀ : PointCondition k}

/-- A point condition which pulling back and smaller boxes reflect. -/
structure IsExactCondition (P : PointCondition k) : Prop where
  /-- It is local. -/
  isLocalCondition : IsLocalCondition P
  /-- It is reflected by pulling back. -/
  of_preimage : ∀ {l m : ℕ} {kk : Fin (k + 1) → ℕ} (σ : PBordSimplex 0 1 (k + 1) kk l)
    (f : Fin (m + 1) → Fin (l + 1)) (x : Total 0 (k + 1) m) (w : Fin (k + 1) → ℝ),
    Total.map f x ∈ σ.M → P (Total.map f ⁻¹' σ.M) x w → P σ.M (Total.map f x) w
  /-- It is reflected by smaller boxes. -/
  of_inter : ∀ {l : ℕ} {kk' : Fin (k + 1) → ℕ} (M : Set (Total 0 (k + 1) l))
    (I : ∀ i, IntSimplex (kk' i) l) (x : Total 0 (k + 1) l) (w : Fin (k + 1) → ℝ),
    x.2 ∈ boxFamily I → P (M ∩ Prod.snd ⁻¹' boxFamily I) x w → P M x w

/-- The condition that no point is horizontal is exact. -/
theorem isExactCondition_noPoint : IsExactCondition (noPoint (k := k)) :=
  ⟨isLocalCondition_noPoint, fun _ _ _ _ _ h ↦ h, fun _ _ _ _ _ h ↦ h⟩

/-- The condition of the minima is exact. -/
theorem isExactCondition_minimumPoint : IsExactCondition (minimumPoint (k := k)) :=
  ⟨isLocalCondition_minimumPoint,
    fun σ f x _ hx h ↦ ⟨(isHorizontal_preimage_iff σ f hx).1 h.1,
      h.2.imp fun _ hc ↦ ⟨(isCurveAt_preimage_iff f x).1 hc.1, hc.2⟩⟩,
    fun _ I _ _ hx h ↦ ⟨(isHorizontal_inter_iff I hx).1 h.1,
      h.2.imp fun _ hc ↦ ⟨(isCurveAt_inter_iff I hx).1 hc.1, hc.2⟩⟩⟩

/-- A point is horizontal and the condition fails there. -/
def IsNewPoint (P₀ : PointCondition k) (σ : MarkedSimplex kk l) (x : Total 0 (k + 1) l) : Prop :=
  ∃ hx : x ∈ σ.M, IsHorizontal σ.M x ∧ ¬ P₀ σ.M x (σ.markAt hx)

/-- A family is old exactly when it has no new point. -/
theorem hasPoints_iff (σ : MarkedSimplex kk l) :
    σ.HasPoints P₀ ↔ ∀ x, ¬ IsNewPoint P₀ σ x :=
  ⟨fun h x ⟨hx, hh, hn⟩ ↦ hn (h x hx hh),
    fun h x hx hh ↦ not_not.1 fun hn ↦ h x ⟨hx, hh, hn⟩⟩

/-- The new points of a pulled back family. -/
theorem isNewPoint_spatial_iff (hP₀ : IsExactCondition P₀) (σ : MarkedSimplex kk l)
    (f : Fin (l' + 1) → Fin (l + 1)) (x : Total 0 (k + 1) l') :
    IsNewPoint P₀ (σ.spatial f) x ↔ IsNewPoint P₀ σ (Total.map f x) :=
  ⟨fun ⟨hx, hh, hn⟩ ↦ ⟨hx, (isHorizontal_preimage_iff σ.toPBordSimplex f hx).1 hh,
      fun h ↦ hn (hP₀.isLocalCondition.preimage σ.toPBordSimplex f x _ hx h)⟩,
    fun ⟨hx, hh, hn⟩ ↦ ⟨hx, (isHorizontal_preimage_iff σ.toPBordSimplex f hx).2 hh,
      fun h ↦ hn (hP₀.of_preimage σ.toPBordSimplex f x _ hx h)⟩⟩

/-- The new points of a family in selected intervals. -/
theorem isNewPoint_reindex_iff (hP₀ : IsExactCondition P₀) (σ : MarkedSimplex kk l)
    (g : ∀ i : Fin (k + 1), Fin (kk' i + 1) →o Fin (kk i + 1)) (x : Total 0 (k + 1) l) :
    IsNewPoint P₀ (σ.reindex g) x ↔
      x.2 ∈ boxFamily (fun i ↦ (σ.I i).reindex (g i)) ∧ IsNewPoint P₀ σ x :=
  ⟨fun ⟨hx, hh, hn⟩ ↦ ⟨hx.2, hx.1, (isHorizontal_inter_iff _ hx.2).1 hh,
      fun h ↦ hn (hP₀.isLocalCondition.inter σ.M _ x _ hx.2 h)⟩,
    fun ⟨hb, hx, hh, hn⟩ ↦ ⟨⟨hx, hb⟩, (isHorizontal_inter_iff _ hb).2 hh,
      fun h ↦ hn (hP₀.of_inter σ.M _ x _ hb h)⟩⟩

/-- A horizontal point lies between the intervals in every direction. -/
theorem IsNewPoint.isBetween {σ : MarkedSimplex kk l} {x : Total 0 (k + 1) l}
    (h : IsNewPoint P₀ σ x) (i : Fin (k + 1)) : IsBetween (σ.I i) x.2.2 (x.2.1 i) := by
  obtain ⟨hx, hh, -⟩ := h
  induction i using Fin.lastCases with
  | last => exact not_mem_interval_last σ.toPBordSimplex hx hh
  | cast i => exact not_mem_interval_castSucc σ.toPBordSimplex hx i

/-! ### Centred steps -/

/-- A class of marked curves over the old ones in which a family that is not old has one new
point in each member, continuously in the parameter. -/
structure IsCentredStep (hP₀ : IsExactCondition P₀) (W : Sub (Marked k)) : Prop where
  /-- The old families are in the class. -/
  le : pointsSub P₀ hP₀.isLocalCondition ≤ W
  /-- In a family with a new point each member has one, continuously. -/
  exists_centre : ∀ {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((Marked k).obj K).obj L) (x : Total 0 (k + 1) L.unop.len), W.Mem z →
    IsNewPoint P₀ z x → ∃ c : ExtSimplex L.unop.len → Fin (k + 1) → ℝ, Continuous c ∧
      ∀ x', IsNewPoint P₀ z x' ↔ x'.2.1 = c x'.2.2

namespace IsCentredStep

variable {hP₀ : IsExactCondition P₀} {W : Sub (Marked k)} (h : IsCentredStep hP₀ W)
  {L L' : SimplexCategoryᵒᵖ}

include h

/-- A family is old as soon as one of its faces is. -/
theorem mem_of_simplicial (f : L ⟶ L') (z : ((Marked k).obj K).obj L) (hz : W.Mem z)
    (hf : (pointsSub P₀ hP₀.isLocalCondition).Mem (((Marked k).obj K).map f z)) :
    (pointsSub P₀ hP₀.isLocalCondition).Mem z := by
  refine (hasPoints_iff _).2 fun x hx ↦ ?_
  obtain ⟨c, -, hc⟩ := h.exists_centre z x hz hx
  let s : ExtSimplex L'.unop.len := ExtSimplex.vertex 0
  refine (hasPoints_iff _).1 hf (x.1, c (ExtSimplex.map f.unop.toOrderHom s), s) ?_
  exact (isNewPoint_spatial_iff hP₀ _ f.unop.toOrderHom _).2 ((hc _).2 rfl)

/-- The slots of the new points of a family agree. -/
theorem slotAt_eq {z : ((Marked k).obj K).obj L} (hz : W.Mem z)
    {x x' : Total 0 (k + 1) L.unop.len} (hx : IsNewPoint P₀ z x) (hx' : IsNewPoint P₀ z x') :
    slotAt (MarkedSimplex.toTangSimplex z).I x.2.2 x.2.1 =
      slotAt (MarkedSimplex.toTangSimplex z).I x'.2.2 x'.2.1 := by
  obtain ⟨c, hcont, hc⟩ := h.exists_centre z x hz hx
  rw [(hc x).1 hx, (hc x').1 hx']
  exact slotAt_eq_of_continuous hcont (fun s ↦ ((hc (x.1, c s, s)).2 rfl).isBetween) x.2.2 x'.2.2

/-- A new family has a new point. -/
theorem exists_isNewPoint
    (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    ∃ x, IsNewPoint P₀ z.1 x :=
  not_forall_not.1 fun hn ↦ z.2.2 ((hasPoints_iff _).2 hn)

/-- The slot of a new family, that of its new points. -/
def slot (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K :=
  ⟨slotAt (MarkedSimplex.toTangSimplex z.1).I (h.exists_isNewPoint z).choose.2.2
      (h.exists_isNewPoint z).choose.2.1,
    slotAt_not_isOnBoundary (h.exists_isNewPoint z).choose_spec.isBetween
      ((MarkedSimplex.toTangSimplex z.1).subset_box _ (h.exists_isNewPoint z).choose_spec.1)⟩

/-- The slot of a new family is the slot of each new point. -/
theorem slot_eq (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L)
    {x : Total 0 (k + 1) L.unop.len} (hx : IsNewPoint P₀ z.1 x) :
    (h.slot z).1 = slotAt (MarkedSimplex.toTangSimplex z.1).I x.2.2 x.2.1 :=
  h.slotAt_eq z.2.1 (h.exists_isNewPoint z).choose_spec hx

/-- **The slots of the new families at an index.** -/
def slotMap (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (newPart h.mem_of_simplicial K : SSet.{0}) ⟶
      Canon.discreteSSet (OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K) where
  app L := ↾fun z ↦ h.slot z
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ Subtype.ext <| by
    obtain ⟨x, hx⟩ := h.exists_isNewPoint ((newPart h.mem_of_simplicial K : SSet.{0}).map f z)
    exact (h.slot_eq _ hx).trans
      (h.slot_eq z ((isNewPoint_spatial_iff hP₀ _ f.unop.toOrderHom x).1 hx)).symm

omit h in
/-- An image of a map of the cell is the selection of intervals in the family at the cell. -/
theorem app_eq_map_id {F : Local.Diagram (k + 1)} {S : SSet.{0}}
    (φ : cellWith k S ⟶ F) (z : ((cellWith k S).obj K).obj L) :
    (φ.app K).app L z = (F.map (z.1.down.op : op _ ⟶ K)).app L
      ((φ.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), z.2)) := by
  refine Eq.trans ?_ (ConcreteCategory.congr_hom
    (NatTrans.congr_app (φ.naturality (z.1.down.op : op _ ⟶ K)) L)
      ((ULift.up (𝟙 _), z.2) :
        ((cellWith k S).obj (op (HigherCat.cellIndex (k + 1) (k + 1)))).obj L))
  exact congrArg ((φ.app K).app L) (Prod.ext (ULift.ext _ _ (Category.comp_id _).symm) rfl)

variable {S : SSet.{0}} (φ : cellWith k S ⟶ Marked k)
  (hφ : ∀ {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellWith k S).obj K).obj L), W.Mem ((φ.app K).app L z))
  (hcell : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), ¬ (pointsSub P₀ hP₀.isLocalCondition).Mem
    ((φ.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u)))

omit h hφ in
include hcell in
/-- An image of the cell is old exactly along the boundary. -/
theorem mem_pointsSub_app_iff {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellWith k S).obj K).obj L) :
    (pointsSub P₀ hP₀.isLocalCondition).Mem ((φ.app K).app L z) ↔
      IsOnBoundary (HigherCat.cellIndex (k + 1) (k + 1)) z.1.down := by
  rw [app_eq_map_id φ z]
  set σ := (φ.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), z.2)
  have key : ∀ x, IsNewPoint P₀ σ x →
      (x.2 ∈ boxFamily (fun i ↦ ((MarkedSimplex.toTangSimplex σ).I i).reindex
        ((z.1.down.op : op _ ⟶ K).unop i).toOrderHom) ↔
          ¬ IsOnBoundary (HigherCat.cellIndex (k + 1) (k + 1)) z.1.down) := fun x hx ↦ by
    rw [mem_boxFamily_reindex_iff hx.isBetween,
      slotAt_cell hx.isBetween ((MarkedSimplex.toTangSimplex σ).subset_box _ hx.1),
      Category.comp_id]
    rfl
  refine (hasPoints_iff _).trans ⟨fun hold ↦ not_not.1 fun hg ↦ ?_, fun hg x hx ↦ ?_⟩
  · obtain ⟨x, hx⟩ := not_forall_not.1 fun hn ↦ hcell L z.2 ((hasPoints_iff _).2 hn)
    exact hold x ((isNewPoint_reindex_iff hP₀ σ _ x).2 ⟨(key x hx).2 hg, hx⟩)
  · obtain ⟨hb, hσ⟩ := (isNewPoint_reindex_iff hP₀ σ _ x).1 hx
    exact (key x hσ).1 hb hg

/-- The slot of an image of the cell is the map. -/
theorem slotMap_app {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((cellWith k S).obj K).obj L)
    (hz : (φ.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L) :
    ((h.slotMap K).app L ⟨_, hz⟩ : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K).1 =
      z.1.down := by
  revert hz
  rw [app_eq_map_id φ z]
  intro hz
  obtain ⟨x, hx⟩ := h.exists_isNewPoint ⟨_, hz⟩
  obtain ⟨-, hσ⟩ := (isNewPoint_reindex_iff hP₀ _ _ x).1 hx
  refine (h.slot_eq ⟨_, hz⟩ hx).trans ((slotAt_reindex _).trans ?_)
  rw [slotAt_cell hσ.isBetween ((MarkedSimplex.toTangSimplex _).subset_box _ hσ.1),
    Category.comp_id]
  rfl

include hφ hcell in
/-- **A centred step attaches its cell** when the new families of each slot are read by weak
equivalences and the cell by one. -/
theorem isAttached {R : SSet.{0}} (ρ : S ⟶ R) (hρ : Canon.IsWeakEquivalence ρ)
    (r : ∀ K, (newPart h.mem_of_simplicial K : SSet.{0}) ⟶ R)
    (hr : ∀ (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ)
      (t : OffBoundary (HigherCat.cellIndex (k + 1) (k + 1)) K),
      Canon.IsWeakEquivalence ((slotPart h.mem_of_simplicial h.slotMap t).ι ≫ r K))
    (hcellRead : ∀ (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) (L : SimplexCategoryᵒᵖ)
      (z : ((cellWith k S).obj K).obj L)
      (hz : (φ.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L),
        (r K).app L ⟨_, hz⟩ = ρ.app L z.2) :
    IsAttached (cellBoundaryWithι k S) (attachingMap φ (mem_pointsSub_app_iff (hP₀ := hP₀) φ hcell))
      (Sub.lift φ W hφ) (Sub.homOfLE h.le) :=
  isAttached_of_reading h.mem_of_simplicial h.slotMap φ hφ
    (mem_pointsSub_app_iff (hP₀ := hP₀) φ hcell)
    (fun _ _ z hz ↦ h.slotMap_app φ z hz) h.le ρ hρ r hr hcellRead

end IsCentredStep

end TangleGeneral.Generation
