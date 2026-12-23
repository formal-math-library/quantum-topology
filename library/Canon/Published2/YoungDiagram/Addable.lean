/-
Boxes that can be added to or removed from a Young diagram.
-/
import Canon.Combinatorics.Young.Diagram

/-!
# Addable and removable boxes

The restriction and induction rules of the symmetric groups and of the Hecke and
Birman–Wenzl–Murakami algebras connect the Young diagrams that differ by one box.

## Main definitions

* `Published2.YoungDiagram.IsAddable μ c`: the box `c` can be added to `μ`.
* `Published2.YoungDiagram.IsRemovable μ c`: the box `c` can be removed from `μ`.
-/

namespace Published2.YoungDiagram

/-- The box `c` is **addable** to the Young diagram `μ`: it does not belong to `μ`, and together
with `c` the boxes of `μ` form a Young diagram again.

See more: tuba-wenzl-braided p.14
Convention: `c = (i, j)` is the box in row `i` and column `j`, both counted from 0, and its content is `j - i`. -/
def IsAddable (μ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  c ∉ μ ∧ IsLowerSet (insert c (μ : Set (ℕ × ℕ)))

/-- The box `c` of the Young diagram `μ` is **removable**: the other boxes of `μ` form a Young
diagram.

See more: tuba-wenzl-braided p.14
See more: aiston-morton-idempotents-hecke p.6
Convention: such a box is also called an extreme cell or a corner of the diagram. -/
def IsRemovable (μ : YoungDiagram) (c : ℕ × ℕ) : Prop :=
  μ.IsCorner c

end Published2.YoungDiagram
