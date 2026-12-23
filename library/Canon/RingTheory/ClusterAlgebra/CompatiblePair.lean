import Canon.RingTheory.ClusterAlgebra.Basic
import Canon.Skein.QuantumTorus.Based

namespace Matrix

variable {I I' : Type*} [Fintype I] [Fintype I'] [DecidableEq I] [DecidableEq I']

/-- A pair `(Λ, B̃)` is compatible if `Λ` is a skew-symmetric `m × m` integer matrix and, for every
`j ∈ ex` and `i ∈ [1, m]`, `∑_k b_kj λ_ki = δ_ij d_j` for positive integers `d_j`. Equivalently,
`B̃ᵀ Λ` is the `ex × ex` diagonal matrix `D` with positive entries followed by a zero
`ex × ([1, m] − ex)` block.
See more: berenstein-zelevinsky-quantum-cluster, Definition 3.1.
See more: muller-skein-cluster-marked-surfaces, §7.1, unnumbered. Muller's condition has the
opposite sign: `Λ B̃ = D ι` with `D_ii > 0`, which for skew-symmetric `Λ` says
`B̃ᵀ Λ = −(D | 0)`. So Muller's compatibility matrix `Λ` for `B̃` is `IsCompatiblePair (-Λ) B`.
This is `isCompatiblePair_neg_iff_mul`.
Catalogue: qt-def-compatible-pair-b. -/
structure IsCompatiblePair (Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ) (B : Matrix (I ⊕ I') I ℤ) : Prop where
  /-- `Λ` is skew-symmetric. -/
  transpose_eq_neg : Λᵀ = -Λ
  /-- `B̃ᵀ Λ = (D | 0)` with `D = diag(d_j)`, `d_j > 0`. -/
  exists_diagonal : ∃ d : I → ℤ, (∀ j, 0 < d j) ∧
    ∀ j i, (Bᵀ * Λ) j i = if i = .inl j then d j else 0

/-- The `m × m` matrix `E_ε` of BZ (3.2), for `k ∈ ex` and a sign `ε`. Its entries are
`e_ij = δ_ij` for `j ≠ k`, `e_kk = −1`, and `e_ik = max(0, −ε b_ik)` for `i ≠ k`.
See more: berenstein-zelevinsky-quantum-cluster, §3, unnumbered, formulas (3.1)-(3.4).
Catalogue: qt-con-mutation-matrices-e-and-f. -/
def mutationMatrixE (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) : Matrix (I ⊕ I') (I ⊕ I') ℤ :=
  of fun i j => if j = .inl k then (if i = .inl k then -1 else max (-(ε : ℤ) * B i k) 0)
    else if i = j then 1 else 0

/-- The `n × n` matrix `F_ε` of BZ (3.3), with rows and columns labelled by `ex`, for `k ∈ ex` and
a sign `ε`. Its entries are `f_ij = δ_ij` for `i ≠ k`, `f_kk = −1`, and
`f_kj = max(0, ε b_kj)` for `j ≠ k`.
See more: berenstein-zelevinsky-quantum-cluster, §3, unnumbered, formulas (3.1)-(3.4).
Catalogue: qt-con-mutation-matrices-e-and-f. -/
def mutationMatrixF (B : Matrix (I ⊕ I') I ℤ) (k : I) (ε : ℤˣ) : Matrix I I ℤ :=
  of fun i j => if i = k then (if j = k then -1 else max ((ε : ℤ) * B (.inl k) j) 0)
    else if i = j then 1 else 0

/-- The mutation `μ_k(Λ, B̃) = (Λ', B̃')` of a pair in direction `k ∈ ex`. Here
`Λ' = E_εᵀ Λ E_ε` (BZ (3.4)), written with the sign `ε = +1`, and `B̃' = μ_k(B̃)` is the matrix
mutation `Matrix.mutate`, which for `b_kk = 0` is `E_ε B̃ F_ε` for either sign (BZ (3.1)).
The definition applies to every pair of matrices, so it is wider than the source, which mutates
compatible pairs only. For a compatible pair the two facts on which the source rests its
definition hold (BZ Proposition 3.4): the mutated pair is again compatible, with the same
`B̃ᵀ Λ`, and `E_εᵀ Λ E_ε` is the same for both signs `ε`. Moreover the mutation of compatible
pairs is involutive (BZ Proposition 3.6). The tests of this module prove these facts
(`isCompatiblePair_mutatePair`, `mutationMatrixE_conj_eq_mutatePair_fst`,
`mutatePair_mutatePair_of_isCompatiblePair`). Off compatible pairs nothing of the kind is
claimed: where `b_kk ≠ 0`, `B.mutate k` may differ from `E_ε B̃ F_ε`.
See more: berenstein-zelevinsky-quantum-cluster p.7
See more: berenstein-zelevinsky-quantum-cluster p.6
See more: berenstein-zelevinsky-quantum-cluster, Definition 3.5.
Catalogue: qt-def-mutation-of-a-compatible-pair. -/
def mutatePair (Λ : Matrix (I ⊕ I') (I ⊕ I') ℤ) (B : Matrix (I ⊕ I') I ℤ) (k : I) :
    Matrix (I ⊕ I') (I ⊕ I') ℤ × Matrix (I ⊕ I') I ℤ :=
  ((B.mutationMatrixE k 1)ᵀ * Λ * B.mutationMatrixE k 1, B.mutate k)

end Matrix
