import Canon.TangleGeneral.Assembly.Proofs.LaterMarked
import Canon.TangleGeneral.Higher.Proofs.Pairs.SignedForced
import Canon.TangleGeneral.Higher.Proofs.Pairs.TopForced

/-!
# The families of the later steps with forced members

Above an axis after the first and below the top one the old data of births with a mark which
reads the rows are forced, and so are those with either sign at the top axis.  So when the meets
with the identity attach pairs restricted from these old data, each later step has a family with
forced members from which its aligned meets attach pairs.

## Main results

* `TangleGeneral.Higher.exists_forcedFamily_later`: **the families of the later steps.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismGeneral.Generation (cubeOld cubeRegion)
open TangleGeneral.Local (Sub classesOver)
open TangleGeneral.Values (shape cubeUnitClasses)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Higher

/-- **Above each axis after the first there is a family with forced members from which the aligned
meets attach pairs**, when they attach pairs restricted from the old data of births below the top
axis and from those with either sign at it. -/
theorem exists_forcedFamily_later {j m : ℕ} {C : Local.Diagram (j + 1 + (m + 2))}
    (hC : IsTangleTarget (j + 1) C) (hle : cubeOld (j + 1 + m) ≤ cubeRegion (j + 1 + m))
    (v : Fin (m + 2) → Mark (j + 1) (m + 1))
    (hv : ∀ p : Fin (m + 2), (p : ℕ) ≤ m → ReadsRows p (v p))
    (G : InnerProduct (j + 1 + (m + 2)))
    (hpairs : ∀ (p : Fin (m + 2)) (hp : (p : ℕ) ≤ m), 1 ≤ (p : ℕ) →
      HasAlignedPairs (birthOldCells (k := j + 1) (n := m) (𝟙 _) hle hp (hv p hp)))
    (htopPairs : HasAlignedPairs (signedOldCells (k := j + 1) (n := m) G
      (𝟙 (rowFrameSet (j + 1) (m + 1) (Fin.last (m + 1)) : SSet.{0})) hle))
    (p : Fin (m + 2)) (h₁ : 1 ≤ (p : ℕ)) :
    ∃ (B₁ : SSet.{0}) (u₁ : (shape (cubeOld (j + 1 + m))).toDiagram ⋙ tensorRight B₁ ⟶
        (markedPart (j + 1) (m + 1) ((p : ℕ) + 1)).toDiagram),
      (∀ a : B₁ _⦋0⦌, ∃ (a' : B₁ _⦋0⦌) (w : (shape (cubeOld (j + 1 + m))).toDiagram ⟶
          (markedPart (j + 1) (m + 1) ((p : ℕ) + 1)).toDiagram),
        SSet.π₀.mk a' = SSet.π₀.mk a ∧
        mapSpace.ofHom w = (Local.member _ _ B₁).app (op ⦋0⦌) (a', mapSpace.ofHom u₁) ∧
        classesOver (Canon.InjectiveReplacement.obj C) w
          (cubeUnitClasses (j := j + 1 + m)
            (Values.plane_replacement hC (Nat.le_add_right (j + 1) (m + 1))).1) = Set.univ) ∧
      HasAlignedPairs u₁ := by
  induction p using Fin.lastCases with
  | cast q =>
    have hp : (q.castSucc : ℕ) ≤ m := Nat.le_of_lt_succ q.isLt
    cases m with
    | zero => exact absurd h₁ (by omega)
    | succ n =>
      exact ⟨_, _, exists_forced_member_birthOldCells h₁ hp hC hle (hv _ hp), hpairs _ hp h₁⟩
  | last => exact ⟨_, _, exists_forced_member_signedOldCells hC G hle, htopPairs⟩

end TangleGeneral.Higher

end
