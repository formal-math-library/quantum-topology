import Canon.Lemmas.HigherCat.CellBoundary
import Canon.TangleGeneral.Higher.Proofs.Birth.SlotSide

/-!
# The sides of the ends of a start at a slot

A slot of the cell off its boundary takes both values in every direction, so in every direction the
first interval of its start is below the origin and the last one above.

## Main results

* `TangleGeneral.Higher.sideOf_startIntervals_ends`: **the ends are on the two sides.**
-/

open CategoryTheory Simplicial Opposite HigherBord HigherTangle
open TangleGeneral.Generation (OffBoundary IsOnBoundary slotAt side)

noncomputable section

namespace TangleGeneral.Higher

variable {k m : ℕ} {K : (Fin (k + (m + 2)) → SimplexCategory)ᵒᵖ}

/-- **In every direction the first interval of the start at a slot off the boundary is below the
origin and the last above it.** -/
theorem sideOf_startIntervals_ends
    (t : OffBoundary (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2))) K) {L : SimplexCategoryᵒᵖ}
    (i : Fin (k + (m + 2))) :
    sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals t.1 i) 0 = false ∧
      sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals t.1 i) (Fin.last _) =
        true := by
  let s : ExtSimplex L.unop.len := ExtSimplex.vertex 0
  have hc : (HigherCat.cellIndex (k + (m + 2)) (k + (m + 2)) i).len = 1 := by
    simp [HigherCat.cellIndex]
  have key : ∀ j, sideOf (fun _ : ExtSimplex L.unop.len ↦ (0 : ℝ)) (startIntervals t.1 i) j =
      true ↔ (((t.1 i).toOrderHom j : Fin _) : ℕ) = 1 := fun j ↦ by
    rw [sideOf_eq_true_iff (fun u ↦ isBetween_startIntervals t.1 u i) continuous_const s]
    have e : ((side (startIntervals (L := L) t.1 i) s 0 j : Fin _) : ℕ) =
        (((t.1 i).toOrderHom j : Fin _) : ℕ) :=
      congrArg (fun f ↦ (((f i).toOrderHom j : Fin _) : ℕ)) (slotAt_startIntervals t.1 s)
    rw [← e]
    exact ⟨fun h ↦ by rw [h]; rfl, fun h ↦ Fin.ext h⟩
  have hsurj : Function.Surjective (t.1 i).toOrderHom := by
    by_contra hns
    exact t.2 ((HigherCat.mem_representableBoundaryPresheaf_iff.{0} (ULift.up t.1)).2 ⟨i, hns⟩)
  obtain ⟨x, hx⟩ := hsurj ⟨0, Nat.succ_pos _⟩
  obtain ⟨y, hy⟩ := hsurj ⟨1, by omega⟩
  refine ⟨Bool.eq_false_iff.2 fun h ↦ ?_, (key _).2 (le_antisymm ?_ ?_)⟩
  · have := (key 0).1 h
    have hle : (((t.1 i).toOrderHom 0 : Fin _) : ℕ) ≤ ((t.1 i).toOrderHom x : Fin _) :=
      (t.1 i).toOrderHom.monotone (Fin.zero_le x)
    rw [hx] at hle
    simp only at hle
    omega
  · have := ((t.1 i).toOrderHom (Fin.last _)).isLt
    omega
  · have hle : (((t.1 i).toOrderHom y : Fin _) : ℕ) ≤ ((t.1 i).toOrderHom (Fin.last _) : Fin _) :=
      (t.1 i).toOrderHom.monotone (Fin.le_last y)
    rw [hy] at hle
    exact hle

end TangleGeneral.Higher
