import Canon.TangleGeneral.Generation.Proofs.Attached
import Canon.TangleGeneral.Generation.Proofs.Classes.Filtration

/-!
# The map of the cell of an extremum

A family of marked members in the cell, natural in the simplices of parameters, gives a map of
the cell with parameters into the marked curves. When the horizontal points of the
members are those at the origins, which every member contains, a condition on the horizontal
points of a member is one at the origins.

## Main definitions

* `TangleGeneral.Generation.CellFamily`: natural families of marked members in the cell.
* `TangleGeneral.Generation.CellFamily.cellMap`: their maps of the cell with parameters.

## Main results

* `TangleGeneral.Generation.CellFamily.mem_cellMap`: values in a class that has the members.
* `TangleGeneral.Generation.CellFamily.IsCentred.hasPoints_member_iff`: conditions on members are
  conditions at the origins.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Local (Diagram Sub)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ}

/-- The numbers of gaps of the cell of an extremum. -/
abbrev cellLengths (k : ℕ) : Fin (k + 1) → ℕ :=
  fun i ↦ (HigherCat.cellIndex (k + 1) (k + 1) i).len

/-- They are all one. -/
theorem cellLengths_eq (i : Fin (k + 1)) : cellLengths k i = 1 := by
  simp [cellLengths, HigherCat.cellIndex, Nat.le_of_lt_succ i.2]

/-- A family of marked members in the cell, natural in simplices of parameters. -/
structure CellFamily (k : ℕ) (S : SSet.{0}) where
  /-- The member of a simplex of parameters. -/
  member : ∀ {l : SimplexCategoryᵒᵖ}, S.obj l → MarkedSimplex (cellLengths k) l.unop.len
  /-- The members commute with the structure maps. -/
  member_map : ∀ {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l') (z : S.obj l),
    member (S.map f z) = (member z).spatial f.unop.toOrderHom

namespace CellFamily

variable {S : SSet.{0}} (E : CellFamily k S)

/-- **The map of the cell with parameters**: the member restricted to the selected intervals. -/
def cellMap : cellWith k S ⟶ Marked k where
  app K :=
    { app := fun _ ↦ TypeCat.ofHom fun z ↦ (E.member z.2).reindex fun i ↦ (z.1.down i).toOrderHom
      naturality := fun l l' f ↦ by
        ext z
        change (E.member (S.map f z.2)).reindex _ = ((E.member z.2).reindex _).spatial _
        rw [E.member_map, MarkedSimplex.spatial_reindex]
        rfl }
  naturality K K' a := by
    ext l z
    exact (MarkedSimplex.reindex_comp (fun i ↦ (z.1.down i).toOrderHom)
      (fun i ↦ (a.unop i).toOrderHom) (E.member z.2)).symm

/-- **The values lie in a class that has the members.** -/
theorem mem_cellMap (W : Sub (Marked k))
    (h : ∀ {l : SimplexCategoryᵒᵖ} (z : S.obj l),
      W.Mem (K := op (HigherCat.cellIndex (k + 1) (k + 1))) (l := l) (E.member z))
    {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((cellWith k S).obj K).obj l) : W.Mem ((E.cellMap.app K).app l z) :=
  W.mem_app (d := op (HigherCat.cellIndex (k + 1) (k + 1))) z.1.down.op (h z.2)

/-- The members contain the origins and are horizontal exactly there. -/
structure IsCentred : Prop where
  /-- The origin is a point of every member. -/
  origin_mem : ∀ {l : SimplexCategoryᵒᵖ} (z : S.obj l) (s : ExtSimplex l.unop.len),
    (((0 : Fin 0 → ℝ), (0 : Fin (k + 1) → ℝ), s) : Total 0 (k + 1) l.unop.len) ∈ (E.member z).M
  /-- Exactly the origins are horizontal. -/
  horizontal_iff : ∀ {l : SimplexCategoryᵒᵖ} (z : S.obj l) x, x ∈ (E.member z).M →
    (IsHorizontal (E.member z).M x ↔ x.2.1 = 0)

/-- A marked member of the cell in a class of local conditions is one with the condition at the
origins. -/
theorem IsCentred.hasPoints_member_iff (hE : E.IsCentred) (P : PointCondition k)
    {l : SimplexCategoryᵒᵖ} (z : S.obj l) :
    (E.member z).HasPoints P ↔ ∀ s : ExtSimplex l.unop.len,
      P (E.member z).M ((0 : Fin 0 → ℝ), 0, s)
        ((E.member z).markAt (hE.origin_mem z s)) := by
  refine ⟨fun h s ↦ h _ _ ((hE.horizontal_iff z _ (hE.origin_mem z s)).2 rfl),
    fun h x hx hh ↦ ?_⟩
  obtain ⟨x₀, x₁, s⟩ := x
  obtain rfl : x₁ = 0 := (hE.horizontal_iff z _ hx).1 hh
  obtain rfl : x₀ = 0 := Subsingleton.elim _ _
  exact h s

/-- **The member at the identity is not old** when the old condition fails at an origin, as the
attachment of the cell needs. -/
theorem IsCentred.not_mem_cellMap_id (hE : E.IsCentred) {P : PointCondition k}
    (hP : IsLocalCondition P) {L : SimplexCategoryᵒᵖ} (u : S.obj L)
    {s : ExtSimplex L.unop.len}
    (h : ¬ P (E.member u).M ((0 : Fin 0 → ℝ), 0, s)
      ((E.member u).markAt (hE.origin_mem u s))) :
    ¬ (pointsSub P hP).Mem
      ((E.cellMap.app (op (HigherCat.cellIndex (k + 1) (k + 1)))).app L (ULift.up (𝟙 _), u)) := by
  intro hmem
  have hmem' : ((E.member u).reindex fun _ ↦ OrderHom.id).HasPoints P := hmem
  rw [MarkedSimplex.reindex_id] at hmem'
  exact h ((hE.hasPoints_member_iff E P u).1 hmem' s)

end CellFamily

end TangleGeneral.Generation
