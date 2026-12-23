import Canon.HigherCat.ExtendedSingular
import Canon.TangleGeneral.Higher.Proofs.Slots.CentredStep

/-!
# Readings at the marked point of a centred step

Let a value in a space be given at the marked points of the families, continuously in the point
and the parameter, naturally in the simplex and in the selection of intervals.  Then the new
families of a centred step are read in the singular set of the space by the value at their marked
points, and a cell of such families is read by the values in its members.

## Main definitions

* `TangleGeneral.Higher.PointMarking.PointValue M R`: natural values at the marked points.
* `TangleGeneral.Higher.IsCentredStep.centre`: the marked point of each member.
* `TangleGeneral.Higher.IsCentredStep.reading`, `cellReading`: the readings.

## Main results

* `TangleGeneral.Higher.IsCentredStep.reading_app_cell`: the reading of an image of the cell.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
open TangleGeneral.Local (Diagram Sub)
open TangleGeneral.Generation (newPart)

noncomputable section

namespace TangleGeneral.Higher

variable {N : ℕ} {F : Diagram N}

namespace PointMarking

/-- The marked points of a family with their parameters. -/
abbrev Point (M : PointMarking F) {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : (F.obj K).obj L) : Type :=
  {p : (Fin N → ℝ) × ExtSimplex L.unop.len // M.IsPoint z p.1 p.2}

/-- **Values at the marked points**, continuous in the point and the parameter and natural. -/
structure PointValue (M : PointMarking F) (R : Type) [TopologicalSpace R] where
  /-- The values of a family. -/
  value : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ} (z : (F.obj K).obj L),
    C(M.Point z, R)
  /-- They pull back. -/
  value_map : ∀ {K} {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (F.obj K).obj L) (y s)
    (h : M.IsPoint ((F.obj K).map f z) y s), value ((F.obj K).map f z) ⟨(y, s), h⟩ =
      value z ⟨(y, ExtSimplex.map f.unop.toOrderHom s), (M.isPoint_map f z y s).1 h⟩
  /-- Selected intervals keep them. -/
  value_app : ∀ {K K'} (g : K ⟶ K') {L} (z : (F.obj K).obj L) (y s)
    (h : M.IsPoint ((F.map g).app L z) y s),
      value ((F.map g).app L z) ⟨(y, s), h⟩ = value z ⟨(y, s), ((M.isPoint_app g z y s).1 h).2⟩

end PointMarking

namespace IsCentredStep

variable {M : PointMarking F} {W : Sub F} (h : IsCentredStep M W)
  {K K' : (Fin N → SimplexCategory)ᵒᵖ} {L L' : SimplexCategoryᵒᵖ}

/-- The marked point of each member of a new family. -/
def centre (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    ExtSimplex L.unop.len → Fin N → ℝ :=
  (h.exists_centre z.1 _ _ z.2.1 (h.exists_point z).choose_spec).choose

/-- The marked points move continuously. -/
theorem continuous_centre (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    Continuous (h.centre z) :=
  (h.exists_centre z.1 _ _ z.2.1 (h.exists_point z).choose_spec).choose_spec.1

/-- The marked points of a new family are its centres. -/
theorem isPoint_iff_centre (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L)
    (y : Fin N → ℝ) (s : ExtSimplex L.unop.len) : M.IsPoint z.1 y s ↔ y = h.centre z s :=
  (h.exists_centre z.1 _ _ z.2.1 (h.exists_point z).choose_spec).choose_spec.2 y s

/-- The centre of a member is marked. -/
theorem isPoint_centre (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L)
    (s : ExtSimplex L.unop.len) : M.IsPoint z.1 (h.centre z s) s :=
  (h.isPoint_iff_centre z _ s).2 rfl

/-- The centres as marked points with their parameters. -/
def centrePoint (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len, M.Point z.1) where
  toFun s := ⟨(h.centre z s, s), h.isPoint_centre z s⟩
  continuous_toFun := ((h.continuous_centre z).prodMk continuous_id).subtype_mk _

variable {R : Type} [TopologicalSpace R] (v : M.PointValue R)

/-- **The values at the centres.** -/
def reading (K : (Fin N → SimplexCategory)ᵒᵖ) :
    (newPart h.mem_of_simplicial K : SSet.{0}) ⟶
      ContinuousMap.yonedaPresheaf extSimplexTop R where
  app L := ↾fun z ↦ (v.value z.1).comp (h.centrePoint z)
  naturality L L' f := ConcreteCategory.hom_ext _ _ fun z ↦ ContinuousMap.ext fun s ↦ by
    let z' := (newPart h.mem_of_simplicial K : SSet.{0}).map f z
    refine (v.value_map f z.1 _ s (h.isPoint_centre z' s)).trans ?_
    exact congrArg (v.value z.1) (Subtype.ext (Prod.ext
      ((h.isPoint_iff_centre z _ _).1 ((M.isPoint_map f z.1 _ s).1 (h.isPoint_centre z' s))) rfl))

/-- Selected intervals keep the reading of a new family which stays new. -/
theorem reading_app (g : K ⟶ K') (z : (newPart h.mem_of_simplicial K : SSet.{0}).obj L)
    (hz : (F.map g).app L z.1 ∈ (newPart h.mem_of_simplicial K').obj L) :
    (h.reading v K').app L ⟨_, hz⟩ = (h.reading v K).app L z :=
  ContinuousMap.ext fun s ↦ (v.value_app g z.1 _ s (h.isPoint_centre ⟨_, hz⟩ s)).trans
    (congrArg (v.value z.1) (Subtype.ext (Prod.ext ((h.isPoint_iff_centre z _ _).1
      ((M.isPoint_app g z.1 _ s).1 (h.isPoint_centre ⟨_, hz⟩ s)).2) rfl)))

variable {S : SSet.{0}}
  (φ : HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S ⟶ F)
  (hφ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L),
      W.Mem ((φ.app K).app L z))
  (hcell : ∀ (L : SimplexCategoryᵒᵖ) (u : S.obj L), ¬ M.unmarked.Mem
    ((φ.app (op (HigherCat.cellIndex N N))).app L (ULift.up (𝟙 _), u)))

/-- The members of the cell at the identity as new families. -/
def cellMembers : S ⟶ (newPart h.mem_of_simplicial (op (HigherCat.cellIndex N N)) : SSet.{0}) where
  app L := ↾fun u ↦ ⟨(φ.app (op (HigherCat.cellIndex N N))).app L (ULift.up (𝟙 _), u),
    hφ _, hcell L u⟩
  naturality L _ f := ConcreteCategory.hom_ext _ _ fun u ↦ Subtype.ext
    (NatTrans.naturality_apply (φ.app (op (HigherCat.cellIndex N N))) f
      ((ULift.up (𝟙 _), u) : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙
        tensorRight S).obj (op (HigherCat.cellIndex N N))).obj L))

/-- **The values in the members of the cell.** -/
def cellReading : S ⟶ ContinuousMap.yonedaPresheaf extSimplexTop R :=
  h.cellMembers φ hφ hcell ≫ h.reading v (op (HigherCat.cellIndex N N))

/-- **An image of the cell is read by its value.** -/
theorem reading_app_cell
    (z : ((HigherCat.representable.{0} (HigherCat.cellIndex N N) ⋙ tensorRight S).obj K).obj L)
    (hz : (φ.app K).app L z ∈ (newPart h.mem_of_simplicial K).obj L) :
    (h.reading v K).app L ⟨_, hz⟩ = (h.cellReading v φ hφ hcell).app L z.2 := by
  revert hz
  rw [app_eq_map_id φ z]
  intro hz
  exact h.reading_app v (z.1.down.op : op _ ⟶ K) ((h.cellMembers φ hφ hcell).app L z.2) hz

end IsCentredStep

end TangleGeneral.Higher

end
