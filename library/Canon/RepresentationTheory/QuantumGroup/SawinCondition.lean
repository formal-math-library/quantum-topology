import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.LinearAlgebra.Matrix.Defs


namespace QuantumGroup

variable {I : Type*} [Fintype I]

def sawinHalf (l : ℕ) : ℕ :=
  if Odd l then l else l / 2


def IsNormalisedSymmetriser (A : Matrix I I ℤ) (d : I → ℕ) : Prop :=
  (∀ i, 0 < d i) ∧ (∀ i j, (d i : ℤ) * A i j = d j * A j i) ∧ ∀ _ : I, ∃ j, d j = 1

end QuantumGroup
