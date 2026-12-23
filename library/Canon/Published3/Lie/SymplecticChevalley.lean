/-
The Chevalley generators of the symplectic Lie algebra.
-/
import Mathlib.Algebra.Lie.Classical

/-!
# Chevalley generators of the symplectic Lie algebra

The Lie algebra `sp(2n)` consists of the matrices with the `n × n` blocks `A`, `B`, `C`, `-Aᵀ`,
where `B` and `C` are symmetric.  Its diagonal matrices form a Cartan subalgebra.  With `ε_i` the
`i`-th diagonal entry, the simple roots are `α_i = ε_i - ε_(i+1)` for `i < n` and the long root
`α_n = 2 ε_n`.

## Main definitions

For `n = k + 1` and the simple root `α_i`, counted from `0` to `k`:

* `Published3.Symplectic.chevalleyE`: the root vector `e_i` of `α_i`.
* `Published3.Symplectic.chevalleyF`: the root vector `f_i` of `-α_i`.
* `Published3.Symplectic.chevalleyH`: the coroot `h_i = [e_i, f_i]`.
-/

namespace Published3.Symplectic

open Matrix LieAlgebra.Symplectic

variable {R : Type*} [CommRing R]

/-- The element of `sp(2n)` with the blocks `A`, `B`, `C` and `-Aᵀ`, for symmetric `B` and `C`. -/
def ofBlocks {n : Type*} [Fintype n] [DecidableEq n] (A B C : Matrix n n R) (hB : Bᵀ = B)
    (hC : Cᵀ = C) : sp n R :=
  ⟨fromBlocks A B C (-Aᵀ), by
    rw [sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule,
      Matrix.IsSkewAdjoint, Matrix.IsAdjointPair, Matrix.J, fromBlocks_transpose, hB, hC,
      fromBlocks_neg, fromBlocks_multiply, fromBlocks_multiply]
    simp⟩

variable (R) {k : ℕ}

/-- The Chevalley generators `e_i` of the Lie algebra `sp(2n)`, `n = k + 1`: for `i < k` the root
vector of `ε_i - ε_(i+1)`, which has the matrix unit `E_(i,i+1)` in its upper left block and
`-E_(i+1,i)` in its lower right block, and for `i = k` the root vector of the long root `2 ε_k`,
which has `E_(k,k)` in its upper right block.

See more: kirillov-jr-lie-groups-lie-algebras p.127 -/
def chevalleyE : Fin (k + 1) → sp (Fin (k + 1)) R :=
  Fin.lastCases
    (ofBlocks 0 (single (Fin.last k) (Fin.last k) 1) 0 (transpose_single _ _ _) transpose_zero)
    fun i => ofBlocks (single i.castSucc i.succ 1) 0 0 transpose_zero transpose_zero

/-- The Chevalley generators `f_i` of the Lie algebra `sp(2n)`, `n = k + 1`: for `i < k` the root
vector of `ε_(i+1) - ε_i`, which has the matrix unit `E_(i+1,i)` in its upper left block and
`-E_(i,i+1)` in its lower right block, and for `i = k` the root vector of `-2 ε_k`, which has
`E_(k,k)` in its lower left block.

See more: kirillov-jr-lie-groups-lie-algebras p.127 -/
def chevalleyF : Fin (k + 1) → sp (Fin (k + 1)) R :=
  Fin.lastCases
    (ofBlocks 0 0 (single (Fin.last k) (Fin.last k) 1) transpose_zero (transpose_single _ _ _))
    fun i => ofBlocks (single i.succ i.castSucc 1) 0 0 transpose_zero transpose_zero

/-- The Chevalley generators `h_i` of the Lie algebra `sp(2n)`, `n = k + 1`, the simple coroots.
They are diagonal matrices: the upper left block is `E_(i,i) - E_(i+1,i+1)` for `i < k` and
`E_(k,k)` for `i = k`, and the lower right block is its negative.

See more: kirillov-jr-lie-groups-lie-algebras p.127 -/
def chevalleyH : Fin (k + 1) → sp (Fin (k + 1)) R :=
  Fin.lastCases (ofBlocks (single (Fin.last k) (Fin.last k) 1) 0 0 transpose_zero transpose_zero)
    fun i => ofBlocks (single i.castSucc i.castSucc 1 - single i.succ i.succ 1) 0 0 transpose_zero
      transpose_zero

end Published3.Symplectic
