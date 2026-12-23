/-
Hook partitions.
-/
import Mathlib.Combinatorics.Young.YoungDiagram

/-!
# Hook partitions

The Young diagrams that consist of one row and one column.  They are the only diagrams whose
characters do not vanish on the long cycles, so the power sums are alternating sums of their Schur
functions.

## Main definitions

* `Published2.YoungDiagram.hook a b`: the hook with arm of length `a` and leg of length `b`.
-/

open Finset

namespace Published2.YoungDiagram

/-- The *hook* `(a|b)`: the Young diagram of the partition of `a + b + 1` into one part `a + 1` and
`b` parts `1`.  It consists of a corner cell, an arm of `a` cells in its row and a leg of `b` cells
in its column.

See more: morton-manchon-geometrical-relations-plethysms p.11 -/
def hook (a b : ℕ) : YoungDiagram where
  cells := {c ∈ range (b + 1) ×ˢ range (a + 1) | c.1 = 0 ∨ c.2 = 0}
  isLowerSet := by
    intro c d hd hc
    simp only [mem_coe, mem_filter, mem_product, mem_range] at hc ⊢
    have := hd.1
    have := hd.2
    omega

end Published2.YoungDiagram
