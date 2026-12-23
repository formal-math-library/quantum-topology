/-
The birth of an unknot in a grid diagram.
-/
import Canon.Grid.Diagram
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# The birth of an unknot in a grid diagram

Two new columns beside each other and two new rows above each other are inserted into a grid
diagram.  The four squares that they share get two `O`s and two `X`s, which make a small unknot
apart from the rest of the link.

## Main definitions

* `Published3.Grid.birth G p q`: the grid diagram `G` with a small unknot added, whose columns stand
  before the column `p` and whose rows lie below the row `q` of `G`.
-/

namespace Published3

namespace Grid

variable {n : ℕ}

/-- The numbers from `0` to `n + 1` with the two numbers `p` and `p + 1` taken out: these go to
`none` and `some none`, and the others are renumbered in order. -/
def removeTwo (p : Fin (n + 1)) : Fin (n + 2) ≃ Option (Option (Fin n)) :=
  (finSuccEquiv' p.castSucc).trans (finSuccEquiv' p).optionCongr

theorem removeTwo_castSucc (p : Fin (n + 1)) : removeTwo p p.castSucc = none := by
  rw [removeTwo, Equiv.trans_apply, finSuccEquiv'_at]
  rfl

theorem removeTwo_succ (p : Fin (n + 1)) : removeTwo p p.succ = some none := by
  rw [removeTwo, Equiv.trans_apply, ← Fin.succAbove_castSucc_self, finSuccEquiv'_succAbove,
    Equiv.optionCongr_apply, Option.map_some, finSuccEquiv'_at]

/-- The permutation `σ` of `n` numbers with two more numbers inserted: it takes `p` to `q` and
`p + 1` to `q + 1`, and the other numbers, renumbered in order, as `σ` does. -/
def insertTwo (p q : Fin (n + 1)) (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 2)) :=
  (removeTwo p).trans (σ.optionCongr.optionCongr.trans (removeTwo q).symm)

/-- The **birth** of an unknot in the grid diagram `G`: two adjacent new columns are inserted before
the column `p` and two adjacent new rows below the row `q`, and the four squares that they share
carry a small unknot, with its `O`s in the lower left and the upper right square and its `X`s in the
two others.  The decorations of `G` keep their order.  The link of the new diagram is the split
union of the link of `G` and an unknot.

Original citation: Ozsváth, Stipsicz, Szabó, Grid Homology for Knots and Links.
See more: Baldwin, Lidman, Wong, Lagrangian cobordisms and Legendrian invariants in knot Floer homology,
arXiv:1907.09654, Section 3.2, Figure 10
Convention: the new columns get the numbers p and p + 1 and the new rows the numbers q and q + 1, where p and q run from 0 to the grid number of G; the new O's stand on the rising diagonal. -/
def birth (G : Grid.Diagram n) (p q : Fin (n + 1)) : Grid.Diagram (n + 2) where
  O := insertTwo p q G.O
  X := Equiv.swap q.castSucc q.succ * insertTwo p q G.X
  O_ne_X i h := by
    have h1 := congrArg (removeTwo q) h
    rw [Equiv.Perm.mul_apply, ← (removeTwo q).injective.swap_apply, removeTwo_castSucc,
      removeTwo_succ] at h1
    simp only [insertTwo, Equiv.trans_apply, Equiv.apply_symm_apply] at h1
    generalize removeTwo p i = a at h1
    match a with
    | none => simp at h1
    | some none => simp at h1
    | some (some j) => exact G.O_ne_X j (by simpa [Equiv.swap_apply_def] using h1)

end Grid

end Published3
