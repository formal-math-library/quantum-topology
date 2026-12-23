/-
Compatible pairs of matrices.
-/
import Mathlib.Data.Matrix.Mul

/-!
# Compatible pairs

An exchange matrix `B` and a skew-symmetric integer matrix `Λ` form a compatible pair when the
product `Λ * B` is a positive diagonal matrix on the exchangeable indices, with zero rows at the
other indices. These are the pairs of matrices of the quantum seeds.

## Main definitions

* `Published3.QuantumSeed.compatDiagonal`: the diagonal entries of a compatible pair.
* `Published3.QuantumSeed.IsCompatiblePair`: the condition on the pair.
-/

namespace Published3.QuantumSeed

open Matrix

variable {ι : Type*} [Fintype ι] {ex : Finset ι}

/-- The integer `d j` that a compatible pair of matrices `(B, Λ)` attaches to an exchangeable index
`j`: the entry of the product `Λ * B` in the row and the column of `j`.

See more: berenstein-zelevinsky-quantum-cluster p.5
See more: muller-skein-cluster-marked-surfaces p.28
Convention: the sign of Muller, `Λ * B = D`; Berenstein and Zelevinsky have `Bᵀ * Λ = D`, so their `Λ` is minus this one; the value is defined for all pairs of matrices. -/
def compatDiagonal (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) (j : ex) : ℤ :=
  (Λ * B) j j

/-- The exchange matrix `B`, with a column for each exchangeable index, and the matrix `Λ` are a
**compatible pair**: `Λ` is skew-symmetric, and in the column of `j` the product `Λ * B` has a
positive entry `d j` at `j` and zeros elsewhere.

See more: berenstein-zelevinsky-quantum-cluster p.5
See more: muller-skein-cluster-marked-surfaces p.28
Convention: the sign of Muller, `Λ * B = D`; for Berenstein and Zelevinsky the compatible pair is `(-Λ, B)`. -/
def IsCompatiblePair (B : Matrix ι ex ℤ) (Λ : Matrix ι ι ℤ) : Prop :=
  (∀ i j, Λ i j = -Λ j i) ∧
    ∀ j : ex, 0 < compatDiagonal B Λ j ∧ ∀ i : ι, i ≠ j → (Λ * B) i j = 0

end Published3.QuantumSeed
