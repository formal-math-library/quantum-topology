import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.Shape
import Canon.TangleGeneral.Generation.Proofs.PathSlots

/-!
# The boundary of a birth in its cut shape

Doubling the last time, the boundary of the cell times the edge, relative to the ends of the edge,
maps to the shape of a birth: the start to the long cell at the start, the rest to its sides.

## Main definitions

* `TangleGeneral.DimensionOne.doubleTime k`: the cell as the long edge of the long cell.
* `TangleGeneral.DimensionOne.boundaryToShape k`: the map of the boundary to the shape.

## Main results

-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open SSet.stdSimplex (asOrderHom)
open TangleGeneral.Local (Diagram Sub nonSpanning)
open TangleGeneral.Generation (relBoundary IsOnBoundary)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (k : ℕ)

/-- The factor of a direction: two in the last time, one in the others. -/
def timeFactor (i : Fin (k + 1)) : ℕ :=
  if i = Fin.last k then 2 else 1

/-- The length of the long cell is the factor. -/
theorem len_longCell_eq_timeFactor (i : Fin (k + 1)) : (longCell k i).len = timeFactor k i := by
  cases i using Fin.lastCases with
  | cast i => rw [len_longCell_castSucc, timeFactor, if_neg (Fin.castSucc_lt_last i).ne]
  | last => rw [len_longCell_last, timeFactor, if_pos rfl]

/-- A stretched gap of the cell is one of the long cell. -/
theorem mul_timeFactor_lt (i : Fin (k + 1))
    (x : Fin ((cellIndex (k + 1) (k + 1) i).len + 1)) :
    (x : ℕ) * timeFactor k i < (longCell k i).len + 1 := by
  have hx : (x : ℕ) ≤ 1 := by
    have := x.isLt
    have hc : (cellIndex (k + 1) (k + 1) i).len = 1 := by simp [cellIndex, Nat.le_of_lt_succ i.2]
    omega
  rw [len_longCell_eq_timeFactor, Nat.lt_succ_iff]
  exact (Nat.mul_le_mul_right _ hx).trans (one_mul _).le

/-- **The cell as the long edge of the long cell.** -/
def doubleTime : cellIndex (k + 1) (k + 1) ⟶ longCell k := fun i ↦
  SimplexCategory.Hom.mk
    ⟨fun x ↦ ⟨(x : ℕ) * timeFactor k i, mul_timeFactor_lt k i x⟩,
      fun _ _ h ↦ Nat.mul_le_mul_right _ h⟩

/-- The cell times the edge in the long cell times the edge. -/
def doubleTimeMap : representable.{0} (cellIndex (k + 1) (k + 1)) ⋙ tensorRight Δ[1] ⟶
    zigzagDiagram k :=
  Functor.whiskerRight (Functor.whiskerRight (Functor.whiskerRight (yoneda.map (doubleTime k))
    uliftFunctor.{0, 0}) (SimplicialObject.const (Type 0))) (tensorRight Δ[1])

variable {k}

/-- The boundary lands in the shape. -/
theorem mem_birthShape_doubleTimeMap {K : (Fin (k + 1) → SimplexCategory)ᵒᵖ}
    {l : SimplexCategoryᵒᵖ}
    {z : ((representable.{0} (cellIndex (k + 1) (k + 1)) ⋙ tensorRight Δ[1]).obj K).obj l}
    (h : (relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).Mem z) :
    (birthShape k).Mem (((doubleTimeMap k).app K).app l z) := by
  obtain ⟨⟨g⟩, w⟩ := z
  by_cases hw : AtStart w
  · exact Or.inl ⟨hw, trivial⟩
  refine Or.inr ⟨fun x ↦ ?_, ?_⟩
  · change ((g (Fin.last k)).toOrderHom x : ℕ) * timeFactor k (Fin.last k) ≠ 1
    rw [timeFactor, if_pos rfl]
    omega
  rcases h with h | h
  · rw [IsOnBoundary, mem_representableBoundaryPresheaf_iff] at h
    obtain ⟨i, hi⟩ := h
    refine Or.inr ⟨i, by_contra fun hn ↦ hi fun y ↦ ?_⟩
    rw [not_or, not_not, not_not] at hn
    have hy := y.isLt
    have hc : (cellIndex (k + 1) (k + 1) i).len = 1 := by simp [cellIndex, Nat.le_of_lt_succ i.2]
    have hpos : 0 < timeFactor k i := by rw [timeFactor]; split_ifs <;> norm_num
    have h₀ : ((g i).toOrderHom 0 : ℕ) * timeFactor k i = 0 := congrArg Fin.val hn.1
    have h₁ : ((g i).toOrderHom (Fin.last _) : ℕ) * timeFactor k i = timeFactor k i :=
      (congrArg Fin.val hn.2).trans (len_longCell_eq_timeFactor k i)
    rcases (show (y : ℕ) = 0 ∨ (y : ℕ) = 1 by omega) with hy | hy
    · exact ⟨0, Fin.ext (((Nat.mul_eq_zero.1 h₀).resolve_right hpos.ne').trans hy.symm)⟩
    · exact ⟨_, Fin.ext ((Nat.eq_of_mul_eq_mul_right hpos (h₁.trans (one_mul _).symm)).trans
        hy.symm)⟩
  · refine Or.inl fun j ↦ ?_
    change asOrderHom w j = 1
    change ¬ Function.Surjective (asOrderHom w) at h
    simp only [Function.Surjective, not_forall, not_exists] at h
    obtain ⟨e, he⟩ := h
    simp only [AtStart, not_forall] at hw
    obtain ⟨j', hj'⟩ := hw
    have h₁ := he j
    have h₂ := he j'
    revert h₁ h₂ hj'
    generalize asOrderHom w j = a
    generalize asOrderHom w j' = a'
    fin_cases e <;> fin_cases a <;> fin_cases a' <;> simp

variable (k)

/-- **The boundary of a birth in its shape.** -/
def boundaryToShape :
    (relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).toDiagram ⟶
      (birthShape k).toDiagram :=
  Sub.lift ((relBoundary (cellIndex (k + 1) (k + 1)) (SSet.boundary 1)).ι ≫ doubleTimeMap k)
    (birthShape k) fun z ↦ mem_birthShape_doubleTimeMap z.2

end TangleGeneral.DimensionOne
