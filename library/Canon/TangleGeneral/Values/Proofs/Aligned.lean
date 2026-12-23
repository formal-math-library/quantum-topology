import Canon.TangleGeneral.Slices.Proofs.LabelledZero.Coloured

/-!
# The index of two intervals in one direction

The multi-index with two intervals in a given direction and one in every other.

## Main definitions

* `TangleGeneral.Values.alignedIndex j`: two intervals in the direction `j`.
-/

open CategoryTheory Simplicial

noncomputable section

namespace TangleGeneral.Values

variable {d : ℕ}

/-- Two intervals in the direction `j` and one in every other. -/
def alignedIndex (j : Fin d) : Fin d → SimplexCategory :=
  fun i ↦ if i = j then ⦋2⦌ else ⦋1⦌

/-- The lengths of the index of two intervals in the direction `j`. -/
theorem len_alignedIndex (j i : Fin d) :
    (alignedIndex j i).len = if i = j then 2 else 1 := by
  unfold alignedIndex
  split_ifs <;> rfl

end TangleGeneral.Values
