import Canon.TangleGeneral.Generation.Proofs.CentredStep
import Canon.TangleGeneral.Generation.Proofs.Members.CellMap
import Canon.TangleGeneral.Generation.Proofs.Parameters

/-!
# Reading the new families of a centred step at their centres

In a centred step every member of a new family has one new point, its centre, and the turn there
reads the family in the simplices of turns, compatibly with pulling back.  When a sign is known at
the centres, continuous in the parameter, it is read as well.  For a map of the cell whose members
are horizontal at the origin only, the centres are the origins.

## Main definitions

* `TangleGeneral.Generation.horizontalAt`: a horizontal point as a point of the framed family.
* `TangleGeneral.Generation.IsCentredStep.centre`, `IsCentredStep.centrePoint`.
* `TangleGeneral.Generation.IsCentredStep.turnReading`: the turns at the centres.
* `TangleGeneral.Generation.CellFamily.IsCentred.originTurn`: the turns at the origins.

## Main results

* `TangleGeneral.Generation.CellFamily.IsCentred.turnReading_cellMap`: the reading of the cell.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ}

/-- A horizontal point of a family as a horizontal point of its framed curves. -/
def horizontalAt (σ : MarkedSimplex kk l) {x : Total 0 (k + 1) l} (hx : x ∈ σ.M)
    (hh : IsHorizontal σ.M x) : HorizontalPoint σ.toTangSimplex :=
  ⟨⟨(euclid 0 (k + 1) (x.1, x.2.1), x.2.2), euclid_mem_fibre hx⟩, fun v hv ↦ by
    rw [σ.toTangSimplex.tangentSpace_fibre_eq hx] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact hh u hu⟩

/-- A continuous choice of horizontal points gives a continuous path of them. -/
theorem continuous_horizontalAt (σ : MarkedSimplex kk l) {c : ExtSimplex l → Fin (k + 1) → ℝ}
    (hc : Continuous c) (hx : ∀ s, (((0 : Fin 0 → ℝ), c s, s) : Total 0 (k + 1) l) ∈ σ.M)
    (hh : ∀ s, IsHorizontal σ.M ((0 : Fin 0 → ℝ), c s, s)) :
    Continuous fun s ↦ horizontalAt σ (hx s) (hh s) :=
  Continuous.subtype_mk (Continuous.subtype_mk
    (((euclid 0 (k + 1)).continuous.comp (continuous_const.prodMk hc)).prodMk continuous_id) _) _

namespace IsCentredStep

variable {P₀ : PointCondition k} {hP₀ : IsExactCondition P₀} {W : Sub (Marked k)}
  (h : IsCentredStep hP₀ W) {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}

/-- The centres of a new family. -/
def centre (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    ExtSimplex L.unop.len → Fin (k + 1) → ℝ :=
  (h.exists_centre z.1 _ z.2.1 (h.exists_isNewPoint z).choose_spec).choose

/-- The centres move continuously. -/
theorem continuous_centre (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    Continuous (h.centre z) :=
  (h.exists_centre z.1 _ z.2.1 (h.exists_isNewPoint z).choose_spec).choose_spec.1

/-- The new points are the centres. -/
theorem isNewPoint_iff_centre (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L)
    (x : Total 0 (k + 1) L.unop.len) : IsNewPoint P₀ z.1 x ↔ x.2.1 = h.centre z x.2.2 :=
  (h.exists_centre z.1 _ z.2.1 (h.exists_isNewPoint z).choose_spec).choose_spec.2 x

/-- A centre is a new point. -/
theorem isNewPoint_centre (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) : IsNewPoint P₀ z.1 ((0 : Fin 0 → ℝ), h.centre z s, s) :=
  (h.isNewPoint_iff_centre z _).2 rfl

/-- The centres of a pulled back family. -/
theorem centre_map (f : L ⟶ L') (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L)
    (s : ExtSimplex L'.unop.len) :
    h.centre ((newPart h.mem_of_simplicial K : SSet.{0}).map f z) s =
      h.centre z (ExtSimplex.map f.unop.toOrderHom s) :=
  (h.isNewPoint_iff_centre z (0, _, _)).1 ((isNewPoint_spatial_iff hP₀ z.1 f.unop.toOrderHom
    ((0 : Fin 0 → ℝ), _, s)).1
      (h.isNewPoint_centre ((newPart h.mem_of_simplicial K : SSet.{0}).map f z) s))

/-- The centres as horizontal points of the framed curves. -/
def centrePoint (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len, HorizontalPoint (MarkedSimplex.toTangSimplex z.1)) where
  toFun s := horizontalAt z.1 (h.isNewPoint_centre z s).1 (h.isNewPoint_centre z s).2.1
  continuous_toFun := continuous_horizontalAt z.1 (h.continuous_centre z) _ _

/-- The centre points of a pulled back family. -/
theorem spatialHorizontal_centrePoint (f : L ⟶ L')
    (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) (s : ExtSimplex L'.unop.len) :
    spatialHorizontal f.unop.toOrderHom
        (h.centrePoint ((newPart h.mem_of_simplicial K : SSet.{0}).map f z) s) =
      h.centrePoint z (ExtSimplex.map f.unop.toOrderHom s) :=
  Subtype.ext (Subtype.ext (Prod.ext
    (congrArg (fun y ↦ euclid 0 (k + 1) ((0 : Fin 0 → ℝ), y)) (h.centre_map f z s)) rfl))

/-- **The turns at the centres.** -/
def turnReading (K : (Fin (k + 1) → SimplexCategory)ᵒᵖ) :
    (newPart h.mem_of_simplicial K : SSet.{0}) ⟶ turnSet 0 k where
  app L := ↾fun z ↦ readTurn (MarkedSimplex.toTangSimplex z.1) (h.centrePoint z)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ by
    change readTurn _ (h.centrePoint ((newPart h.mem_of_simplicial K : SSet.{0}).map f z)) =
      (turnSet 0 k).map f.unop.op (readTurn _ (h.centrePoint z))
    exact (map_readTurn f.unop (h.centrePoint z) _ (h.spatialHorizontal_centrePoint f z)).symm

end IsCentredStep

namespace CellFamily.IsCentred

variable {S : SSet.{0}} {E : CellFamily k S} (hE : E.IsCentred)

/-- The origins of a member as horizontal points. -/
def originPoint {L : SimplexCategoryᵒᵖ} (u : S.obj L) :
    C(ExtSimplex L.unop.len, HorizontalPoint (E.member u).toTangSimplex) where
  toFun s := horizontalAt (E.member u) (hE.origin_mem u s)
    ((hE.horizontal_iff u _ (hE.origin_mem u s)).2 rfl)
  continuous_toFun := continuous_horizontalAt _ continuous_const _ _

/-- **The turns at the origins.** -/
def originTurn : S ⟶ turnSet 0 k where
  app L := ↾fun u ↦ readTurn (E.member u).toTangSimplex (hE.originPoint u)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun u ↦ by
    change readTurn (E.member (S.map f u)).toTangSimplex (hE.originPoint (S.map f u)) =
      (turnSet 0 k).map f (readTurn (E.member u).toTangSimplex (hE.originPoint u))
    have key : ∀ (σ : MarkedSimplex (cellLengths k) L'.unop.len)
        (p : C(ExtSimplex L'.unop.len, HorizontalPoint σ.toTangSimplex)),
        σ = (E.member u).spatial f.unop.toOrderHom →
        (∀ s, (p s).1.1 = (euclid 0 (k + 1) ((0 : Fin 0 → ℝ), 0), s)) →
        readTurn σ.toTangSimplex p =
          (turnSet 0 k).map f (readTurn (E.member u).toTangSimplex (hE.originPoint u)) := by
      rintro σ p rfl hp
      exact (map_readTurn (z := (E.member u).toTangSimplex) f.unop (hE.originPoint u) p
        fun s ↦ Subtype.ext (Subtype.ext (by
          change ((p s).1.1.1, ExtSimplex.map f.unop.toOrderHom (p s).1.1.2) = _
          rw [hp s]
          rfl))).symm
    exact key _ _ (E.member_map f u) fun s ↦ rfl

/-- **The reading of the cell is the turn at the origin.** -/
theorem turnReading_cellMap {P₀ : PointCondition k} {hP₀ : IsExactCondition P₀}
    {W : Sub (Marked k)} (h : IsCentredStep hP₀ W) {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {L : SimplexCategoryᵒᵖ} (z : ((cellWith k S).obj K).obj L)
    (hz : (E.cellMap.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L) :
    (h.turnReading K).app L ⟨_, hz⟩ = hE.originTurn.app L z.2 := by
  refine (readTurn_reindex (z := (E.member z.2).toTangSimplex)
    (fun i ↦ (z.1.down i).toOrderHom) (hE.originPoint z.2) (h.centrePoint ⟨_, hz⟩) fun s ↦ ?_)
  obtain ⟨hx, hh, -⟩ := h.isNewPoint_centre ⟨_, hz⟩ s
  have h0 : h.centre ⟨_, hz⟩ s = 0 :=
    (hE.horizontal_iff z.2 _ hx.1).1 ((isHorizontal_inter_iff _ hx.2).1 hh)
  exact Subtype.ext (Subtype.ext (Prod.ext
    (congrArg (fun y ↦ euclid 0 (k + 1) ((0 : Fin 0 → ℝ), y)) h0) rfl))

end CellFamily.IsCentred

end TangleGeneral.Generation
