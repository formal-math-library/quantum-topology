import Canon.Skein.Cluster.QuantumSurface

namespace IsExchangeMatrixWidening

open Matrix

/-- The exchange matrix of the `A_∞` quiver on `ℕ` (`b_{i,i+1} = 1`, `b_{i+1,i} = −1`), with one
row `(1, 0, 0, …)`. -/
def aInfinity : Matrix (ℕ ⊕ Fin 1) ℕ ℤ :=
  Matrix.of fun r j =>
    Sum.elim (fun i => if j = i + 1 then 1 else if i = j + 1 then -1 else 0)
      (fun _ => if j = 0 then 1 else 0) r

/-- The `A_∞` matrix is an exchange matrix: its principal part is skew-symmetric. -/
theorem aInfinity_isExchangeMatrix : aInfinity.IsExchangeMatrix := by
  rw [IsExchangeMatrix]
  ext i j
  simp only [transpose_apply, neg_apply, toRows₁_apply, aInfinity, of_apply, Sum.elim_inl]
  split_ifs <;> omega

/-- Its index set `[1, N] = ℕ ⊕ Fin 1` is not finite: Muller's `N` does not exist here. -/
theorem not_finite_index : ¬ Finite (ℕ ⊕ Fin 1) :=
  not_finite_iff_infinite.mpr inferInstance

end IsExchangeMatrixWidening
