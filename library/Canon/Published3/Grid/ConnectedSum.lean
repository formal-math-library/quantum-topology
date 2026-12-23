/-
Connected sums of grid diagrams.
-/
import Canon.Grid.Diagram
import Mathlib.Order.Hom.Basic

/-!
# Connected sums of grid diagrams

Two grid diagrams are joined at one square: the second is drawn above the first, the bottom row of
the second upon the top row of the first and one column of the second upon one column of the first,
in such a way that the common square has an `X` of the first and an `O` of the second.  Without
these two decorations this is a grid diagram again, and its link is a connected sum of the two
links.

## Main definitions

* `Published3.Grid.IsConnectedSum G₁ G₂ G`: the grid diagram `G` is a connected sum of `G₁` and
  `G₂`.
-/

namespace Published3

namespace Grid

variable {m n p : ℕ}

/-- The grid diagram `G` is a **connected sum** of the grid diagrams `G₁` and `G₂`, of grid numbers
`p`, `m` and `n` with `p + 1 = m + n`.  The rows of `G` are the rows of `G₁` and above them those
of `G₂`, the top row of `G₁` being also the bottom row of `G₂`.  The columns of `G` are the columns
of `G₁` and those of `G₂`, each in their order, one column `i` of `G₁` being also a column `j` of
`G₂`.  The common square has the `X` of column `i` of `G₁` and the `O` of column `j` of `G₂`.  These
two are left out, and all other decorations of `G₁` and of `G₂` are the decorations of `G`.

The link of `G` arises from the links of `G₁` and `G₂`, which lie on two sides of a plane, by
joining the two components through the common square.

See more: standard textbooks
Convention: rows are numbered from the bottom and columns from the left, from zero on; the columns of the two diagrams may stand in any order among each other; the common square has an `X` of the lower and an `O` of the upper diagram. -/
def IsConnectedSum (G₁ : Grid.Diagram m) (G₂ : Grid.Diagram n) (G : Grid.Diagram p) : Prop :=
  p + 1 = m + n ∧ ∃ (c₁ : Fin m ↪o Fin p) (c₂ : Fin n ↪o Fin p) (i : Fin m) (j : Fin n),
    (∀ a b, c₁ a = c₂ b ↔ a = i ∧ b = j) ∧ (G₁.X i : ℕ) + 1 = m ∧ (G₂.O j : ℕ) = 0 ∧
      (∀ a, (G.O (c₁ a) : ℕ) = G₁.O a) ∧ (∀ a, a ≠ i → (G.X (c₁ a) : ℕ) = G₁.X a) ∧
        (∀ b, (G.X (c₂ b) : ℕ) + 1 = m + G₂.X b) ∧
          ∀ b, b ≠ j → (G.O (c₂ b) : ℕ) + 1 = m + G₂.O b

end Grid

end Published3
