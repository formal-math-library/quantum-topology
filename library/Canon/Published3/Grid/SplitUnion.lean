/-
Split unions of grid diagrams, and connected sums that arise from them by a merge.
-/
import Canon.Grid.Diagram
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Split unions of grid diagrams

A grid diagram placed above and to the right of another one gives a grid diagram again, whose link
is the split union of the two links.  When the two columns in the middle exchange their `X`s, a band
joins the two links, and the result is a connected sum.

## Main definitions

* `Published3.Grid.splitUnion G₁ G₂`: the grid diagram of the split union.
* `Published3.Grid.IsMergeSum G₁ G₂ G`: the grid diagram `G` arises from the split union by a merge
  of the two links, so that it is a connected sum.
-/

namespace Published3

namespace Grid

variable {m n : ℕ}

/-- The grid diagram of the **split union** of the links of `G₁` and `G₂`: the first `m` columns and
rows carry the decorations of `G₁`, and the other `n` columns and rows those of `G₂`.

Original citation: Ozsváth, Stipsicz, Szabó, Grid Homology for Knots and Links.
See more: standard notion (Dey, Doğa, A combinatorial description of the knot concordance invariant epsilon,
arXiv:2010.08505, Section 3)
Convention: the second diagram is placed above and to the right of the first one. -/
def splitUnion (G₁ : Grid.Diagram m) (G₂ : Grid.Diagram n) : Grid.Diagram (m + n) where
  O := finSumFinEquiv.permCongr (Equiv.sumCongr G₁.O G₂.O)
  X := finSumFinEquiv.permCongr (Equiv.sumCongr G₁.X G₂.X)
  O_ne_X i := by
    obtain ⟨a | b, rfl⟩ := finSumFinEquiv.surjective i
    · simpa [Equiv.permCongr_apply] using G₁.O_ne_X a
    · simpa [Equiv.permCongr_apply] using G₂.O_ne_X b

/-- The grid diagram `G` is the **connected sum of `G₁` and `G₂` by a merge**: it arises from their
split union when the last column of `G₁` and the first column of `G₂`, which are adjacent there,
exchange their `X`s.  This cuts the vertical segments of the two columns and joins them crosswise.

Original citation: Ozsváth, Stipsicz, Szabó, Grid Homology for Knots and Links.
See more: standard notion (Dey, Doğa, A combinatorial description of the knot concordance invariant epsilon,
arXiv:2010.08505, Section 3)
Convention: the grid number is the sum of the two grid numbers; in `Published3.Grid.IsConnectedSum` the two diagrams overlap in a square, and the grid number is one less. -/
def IsMergeSum (G₁ : Grid.Diagram m) (G₂ : Grid.Diagram n) (G : Grid.Diagram (m + n)) : Prop :=
  G.O = (splitUnion G₁ G₂).O ∧ ∃ (i : Fin m) (j : Fin n), (i : ℕ) + 1 = m ∧ (j : ℕ) = 0 ∧
    G.X = (splitUnion G₁ G₂).X * Equiv.swap (i.castAdd n) (j.natAdd m)

instance (G₁ : Grid.Diagram m) (G₂ : Grid.Diagram n) (G : Grid.Diagram (m + n)) :
    Decidable (IsMergeSum G₁ G₂ G) := by
  unfold IsMergeSum; infer_instance

end Grid

end Published3
