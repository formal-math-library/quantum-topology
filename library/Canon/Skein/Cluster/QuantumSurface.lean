import Mathlib.Data.Int.Cast.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Exchange matrices of skew-symmetric type

An exchange matrix has a column for each exchangeable index and a row for every index; the rows
of the exchangeable indices form a skew-symmetric square matrix.
-/

namespace Matrix

variable {I I' : Type*}

/-- `B` is an exchange matrix (of skew-symmetric type) for the mutable indices `ex = I` among
`[1, N] = I ⊕ I'`: an `N × ex` integer matrix whose principal part `πB` (its rows in `ex`, `π` the
projection `ℤ^N → ℤ^ex`) is skew-symmetric. The rows outside `ex` are unconstrained; for
`ex = ∅` every (empty) matrix is one. Finiteness of `N` is dropped: Muller's `[1, N]` is finite,
but no `Fintype` instance on `I` or `I'` is required here.
See more: muller-skein-cluster-marked-surfaces, §7.1, unnumbered.
Catalogue: qt-def-exchange-matrix-2. -/
def IsExchangeMatrix (B : Matrix (I ⊕ I') I ℤ) : Prop :=
  B.toRows₁ᵀ = -B.toRows₁

end Matrix
