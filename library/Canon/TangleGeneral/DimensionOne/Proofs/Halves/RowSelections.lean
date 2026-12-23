import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.AlignedOldRow
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.CutBridge
import Canon.TangleGeneral.DimensionOne.Proofs.Halves.LowerRowEnds

/-!
# The rows of a configuration are rows of the grid

The lower row of the configuration over the cube keeps the cuts `0, 1, 3` and the first two times,
the upper one the cuts `0, 2, 3` and the last two.  As maps of the cell of a row they select these
rows of the grid.

## Main definitions

* `TangleGeneral.DimensionOne.gridRow j w`: a row over the cube, from the cell of a row.

## Main results

* `TangleGeneral.DimensionOne.rowSelection_lower`, `rowSelection_upper`: the two rows.
-/

open CategoryTheory Simplicial Opposite
open CobordismLow.Local (pairIndex rowVertices)
open CobordismGeneral.Generation (prefixIndex prefixVertices cubePairIndex)

noncomputable section

namespace TangleGeneral.DimensionOne

variable (j : ℕ)

/-- **A row over the cube, from the cell of a row.** -/
def gridRow (w : ∀ i, Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) ↪o Fin ((pairIndex i).len + 1)) :
    cutCell j ⟶ cubePairIndex j :=
  eqToHom (rowIndex_eq_cutCell j).symm ≫
    fun i ↦ SimplexCategory.Hom.mk (prefixVertices j w i).toOrderHom

section Values

variable {p q : Fin 2 → SimplexCategory} (w : ∀ i, Fin ((q i).len + 1) ↪o Fin ((p i).len + 1))

/-- A row over the cube keeps the values before the last two directions. -/
theorem val_prefixVertices_of_lt (i : Fin (j + 2)) (hi : (i : ℕ) < j)
    (x : Fin ((prefixIndex j q i).len + 1)) : (prefixVertices j w i x : ℕ) = x := by
  induction j with
  | zero => omega
  | succ j ih =>
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact ih i (by simpa using hi) x

/-- On the last two directions it has the values of the row. -/
theorem val_prefixVertices_last (i : Fin (j + 2)) (e : Fin 2) (h : (i : ℕ) = j + e)
    (x : Fin ((prefixIndex j q i).len + 1)) :
    ∃ y : Fin ((q e).len + 1), (y : ℕ) = x ∧ (prefixVertices j w i x : ℕ) = w e y := by
  induction j with
  | zero =>
    obtain rfl : i = e := Fin.ext (h.trans (Nat.zero_add _))
    exact ⟨x, rfl, rfl⟩
  | succ j ih =>
    induction i using Fin.cases with
    | zero => simp at h; omega
    | succ i => exact ih i (by simp at h; omega) x

end Values

/-- The values of a row over the cube in the grid. -/
theorem rowSelection_gridRow {r b : Bool}
    {w : ∀ i, Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) ↪o Fin ((pairIndex i).len + 1)}
    (h₀ : ∀ x : Fin 3, (w 0 x : ℕ) = (if r == b then ![0, 1, 3] else ![0, 2, 3] : Fin 3 → ℕ) x)
    (h₁ : ∀ x : Fin 2, (w 1 x : ℕ) = x + if b then 0 else 1) :
    RowSelection r b (gridRow j w) := by
  refine ⟨fun x ↦ ?_, fun i hi x ↦ ?_, fun x ↦ ?_⟩
  all_goals refine (congrArg Fin.val (show (gridRow j w _).toOrderHom x =
    prefixVertices j w _ (((eqToHom (rowIndex_eq_cutCell j).symm :
      cutCell j ⟶ rowIndex j) _).toOrderHom x) from rfl)).trans ?_
  · obtain ⟨y, hy, e⟩ := val_prefixVertices_last j w (cutAxis j).castSucc 0 rfl
      (((eqToHom (rowIndex_eq_cutCell j).symm : cutCell j ⟶ rowIndex j) _).toOrderHom x)
    rw [e, show (w 0 y : ℕ) = _ from h₀ y]
    have hx := x.isLt
    have hl := (len_cutCell (j := j) (cutAxis j).castSucc).trans (if_pos rfl)
    replace hy : y = clampThree x := Fin.ext (by
      rw [hy, val_eqToHom_rowIndex]
      simp only [clampThree]
      omega)
    subst hy
    cases r <;> cases b <;> rfl
  · rw [val_prefixVertices_of_lt j w i.castSucc (by
      have := i.isLt
      have hne : (i : ℕ) ≠ j := fun e ↦ hi (Fin.ext e)
      simp
      omega), val_eqToHom_rowIndex]
  · obtain ⟨y, hy, e⟩ := val_prefixVertices_last j w (Fin.last (j + 1)) 1 rfl
      (((eqToHom (rowIndex_eq_cutCell j).symm : cutCell j ⟶ rowIndex j) _).toOrderHom x)
    rw [e, show (w 1 y : ℕ) = _ from h₁ y, hy, val_eqToHom_rowIndex]

/-- The vertices of a row over the cube in the grid. -/
theorem gridRow_comp {j : ℕ}
    (rv : ∀ i, Fin ((![⦋2⦌, ⦋1⦌] i).len + 1) ↪o Fin ((pairIndex i).len + 1))
    {K : Fin (j + 1 + (0 + 1)) → SimplexCategory} (f : K ⟶ rowIndex j) :
    (fun i ↦ f i ≫ SimplexCategory.Hom.mk (prefixVertices j rv i).toOrderHom) =
      (f ≫ eqToHom (rowIndex_eq_cutCell j)) ≫ gridRow j rv := by
  refine funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y ↦ ?_))
  refine congrArg (prefixVertices j rv i) (Fin.ext ?_)
  exact ((val_eqToHom_rowIndex j (rowIndex_eq_cutCell j).symm i _).trans
    (val_eqToHom_rowIndex j (rowIndex_eq_cutCell j) i _)).symm

/-- **The lower row is the lower row of the grid.** -/
theorem rowSelection_lower : RowSelection true true (gridRow j lowerRowVertices) :=
  rowSelection_gridRow j (fun x ↦ by fin_cases x <;> rfl) fun _ ↦ rfl

/-- **The upper row is the upper row of the grid.** -/
theorem rowSelection_upper : RowSelection true false (gridRow j rowVertices) :=
  rowSelection_gridRow j (fun x ↦ by fin_cases x <;> rfl) fun x ↦ by fin_cases x <;> rfl

end TangleGeneral.DimensionOne
