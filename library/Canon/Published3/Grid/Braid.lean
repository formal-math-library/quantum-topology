/-
The braid of a planar grid diagram.
-/
import Canon.Grid.Diagram
import Canon.Grid.Rect
import Mathlib.Order.Interval.Finset.Fin

/-!
# The braid of a planar grid diagram

A planar grid diagram becomes a braid when the vertical arc of every column is made to run upwards
from the `O` of the column to its `X`, across the top edge and up again from the bottom edge if the
`X` lies below the `O`.  The horizontal arc of a row runs from the `X` of the row to its `O` and
passes under the vertical arcs that it meets.  The strands then all run upwards, and on the
cylinder, where the top and the bottom edge of the grid are identified, they close up.

## Main definitions

* `Published3.Grid.numStrands G`: the number of strands of the braid of the grid diagram `G`.
* `Published3.Grid.braidWord G`: the braid, as a word in the Artin generators and their inverses.
-/

namespace Published3.Grid

open _root_.Grid (Diagram InOpenArc)

variable {n : ℕ}

/-- The **number of strands** of the braid of a planar grid diagram: the vertical arcs run upwards
from the `O` to the `X` of their column, and those of the columns whose `X` lies below the `O` cross
the horizontal edge of the grid, at its top and again at its bottom.

See more: ozsvath-szabo-cube-resolutions-knot p.40
Convention: the strands are counted at the bottom edge of the grid, where the braid begins. -/
def numStrands (G : Diagram n) : ℕ :=
  (Finset.univ.filter fun c => G.X c < G.O c).card

/-- The columns whose vertical arc passes through the row `j`: going upwards from the `O` of the
column, and from the bottom again after the top, the row `j` is met before the `X`. -/
def columnsThrough (G : Diagram n) (j : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c => InOpenArc (G.O c) (G.X c) j

/-- At every row there are as many strands as at the bottom edge: the vertical arcs that pass
through the row, and the strand that turns in it. -/
theorem card_columnsThrough_add_one (G : Diagram n) (j : Fin n) :
    (columnsThrough G j).card + 1 = numStrands G := by
  have key : (columnsThrough G j).card + (Finset.univ.filter fun c => G.X c ≤ j).card =
      numStrands G + (Finset.univ.filter fun c => G.O c < j).card := by
    simp only [columnsThrough, numStrands, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    have := G.O_ne_X c
    by_cases h₁ : InOpenArc (G.O c) (G.X c) j <;> by_cases h₂ : G.X c ≤ j <;>
      by_cases h₃ : G.X c < G.O c <;> by_cases h₄ : G.O c < j <;>
      simp only [h₁, h₂, h₃, h₄, if_true, if_false] <;> unfold InOpenArc at h₁ <;> omega
  have hX : (Finset.univ.filter fun c => G.X c ≤ j).card = j + 1 := by
    rw [← Fin.card_Iic, ← Finset.card_map G.X.toEmbedding]
    congr 1
    ext r
    simp [Finset.mem_map_equiv]
  have hO : (Finset.univ.filter fun c => G.O c < j).card = j := by
    rw [← Fin.card_Iio, ← Finset.card_map G.O.toEmbedding]
    congr 1
    ext r
    simp [Finset.mem_map_equiv]
  omega

/-- The crossing of the horizontal arc of the row `j` with the vertical arc of the column `c`, if
these arcs cross, as a letter of a braid word.  Its index is the number of strands on its left, and
it is a positive crossing when the horizontal arc, which passes under the vertical one, runs to the
left. -/
def crossing (G : Diagram n) (j c : Fin n) : Option (Fin (numStrands G - 1) × Bool) :=
  if h : c ∈ columnsThrough G j ∧
      (G.X.symm j < c ∧ c < G.O.symm j ∨ G.O.symm j < c ∧ c < G.X.symm j) then
    some (⟨((columnsThrough G j).filter (· < c)).card, by
      have hlt : ((columnsThrough G j).filter (· < c)).card < (columnsThrough G j).card :=
        Finset.card_lt_card (Finset.filter_ssubset.2 ⟨c, h.1, lt_irrefl c⟩)
      have := card_columnsThrough_add_one G j
      omega⟩, decide (G.O.symm j < G.X.symm j))
  else none

/-- The **braid of a planar grid diagram**, as a word in the Artin generators and their inverses.
The vertical arc of a column runs upwards from its `O` to its `X`, leaving the grid at the top and
coming back at the bottom if the `X` lies below the `O`; the horizontal arc of a row runs from its
`X` to its `O` and passes under the vertical arcs.  The letters are the crossings: the rows are read
from the bottom to the top, and the crossings of a row in the order in which its horizontal arc
meets them.

See more: ozsvath-szabo-cube-resolutions-knot p.40
Convention: the braid is read upwards, along its strands, which are numbered from the left; the letter `(i, true)` is a positive crossing of the strands number `i` and `i + 1`, counted from `0`, and `(i, false)` a negative one. -/
def braidWord (G : Diagram n) : List (Fin (numStrands G - 1) × Bool) :=
  (List.finRange n).flatMap fun j =>
    (if G.X.symm j < G.O.symm j then List.finRange n else (List.finRange n).reverse).filterMap
      (crossing G j)

end Published3.Grid
