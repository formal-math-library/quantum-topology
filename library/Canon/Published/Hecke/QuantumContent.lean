import Canon.Published.Hecke.QuantumInteger
import Canon.Published.Young.StandardTableau

/-!
# The quantum content of a cell

The Jucys–Murphy elements of the Hecke algebra of type `A` with quadratic relation
`(T - q) (T + 1) = 0` act on the vector of a standard tableau, in the representation that belongs to a
Young diagram, by the quantum integers of the contents of the cells. For `q = 1` these are the contents
themselves, which are the eigenvalues in the representations of the symmetric group.

## Main definition

* `Published.Hecke.quantumContent q c`: the quantum integer of the content of the cell `c`.
-/

namespace Published.Hecke

/-- The quantum content of the cell `c = (i, j)`, in row `i` and column `j`: the quantum integer
`[j - i]_q = (q ^ (j - i) - 1) / (q - 1)` of its content. It is also called the residue of the cell.

See more: standard textbooks
Convention: `q` is a nonzero element of a field and the quantum integer of `d` is `(q ^ d - 1) / (q - 1)`, not the balanced one; rows and columns are counted from 0, which does not change the content. -/
noncomputable def quantumContent {K : Type*} [Field K] (q : K) (c : ℕ × ℕ) : K :=
  quantumInteger q (Young.content c)

end Published.Hecke
