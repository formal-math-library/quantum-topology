/-
Tests for the grid state at the upper left corners of the squares with an `O`.
-/
import Canon.Published3.Grid.NorthwestState
import Canon.Lemmas.Grid.GradingCut
import Canon.Lemmas.Grid.StateSumDet

/-!
# Tests for the grid state `x^NWO`

Its points on a diagram of a trefoil, and in general; its Maslov grading is zero, which the state
at the lower left corners does not have.
-/

namespace Published3

namespace Grid

namespace NorthwestStateSanity

open Equiv

/-- A diagram of a trefoil with the `O`s in the rows `1, 2, 3, 4, 0` and the `X`s in the rows
`4, 0, 1, 2, 3`: the upper left corners of the squares with an `O` lie on the horizontal circles
`2, 3, 4, 0, 1`. -/
theorem trefoil : (List.finRange 5).map (northwestState
    ⟨finRotate 5, (finRotate 5)⁻¹, by decide⟩) = [2, 3, 4, 0, 1] := by decide

variable {m : ℕ} (G : Grid.Diagram (m + 1))

/-- Below the top row the upper left corner of a square lies one higher than its lower left
corner. -/
theorem northwestState_castSucc {i : Fin (m + 1)} {j : Fin m} (h : G.O i = j.castSucc) :
    northwestState G i = j.succ := by
  rw [northwestState, Perm.mul_apply, h, finRotate_apply, Fin.coeSucc_eq_succ]

/-- In the top row the upper edge of a square lies on the bottom circle of the diagram. -/
theorem northwestState_last {i : Fin (m + 1)} (h : G.O i = Fin.last m) :
    northwestState G i = 0 := by
  rw [northwestState, Perm.mul_apply, h, finRotate_last]

/-- **The Maslov grading of `x^NWO` is zero.** -/
theorem maslov_northwestState : G.maslov (northwestState G) = 0 := by
  obtain ⟨H, hO, -⟩ := G.exists_mul_mul Fin.revPerm 1
  rw [mul_one] at hO
  have h := G.maslov_neg_mul H hO (northwestState G)
  have h1 : Equiv.neg (Fin (m + 1)) * northwestState G = H.O := by
    refine Equiv.ext fun i => ?_
    rw [hO, northwestState, Perm.mul_apply, Perm.mul_apply, Perm.mul_apply, Equiv.neg_apply,
      finRotate_apply, Fin.revPerm_apply]
    induction G.O i using Fin.lastCases with
    | last => rw [Fin.last_add_one, neg_zero, Fin.rev_last]
    | cast j =>
      refine Fin.ext ?_
      rw [Fin.coeSucc_eq_succ, Grid.val_neg_fin, Fin.val_succ, if_neg j.1.succ_ne_zero,
        Fin.val_rev, Fin.val_castSucc]
  rw [h1, H.maslov_O_eq_one_sub] at h
  push_cast at h
  linarith

/-- The state at the lower left corners has another Maslov grading, unless the diagram has only one
row. -/
theorem northwestState_ne (hm : m ≠ 0) : northwestState G ≠ G.O := by
  intro h
  have h1 := maslov_northwestState G
  rw [h, G.maslov_O_eq_one_sub] at h1
  push_cast at h1
  exact hm (by exact_mod_cast (by linarith : (m : ℤ) = 0))

end NorthwestStateSanity

end Grid

end Published3
