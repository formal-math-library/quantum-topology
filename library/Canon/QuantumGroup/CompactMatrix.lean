import Canon.Analysis.CStarAlgebra.MinTensor
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Compact matrix quantum groups

A compact matrix quantum group is a unital C*-algebra with a distinguished matrix whose entries
generate it, such that the matrix and its transpose are invertible and
`Δ u_ij = ∑ k, u_ik ⊗ u_kj` defines a `*`-homomorphism into the minimal tensor product.

## Main definitions

* `CompactMatrixQuantumGroup n`: such an algebra with a unitary fundamental matrix of size `n`.
-/

universe u

/-- A compact matrix quantum group in Woronowicz's sense with a unitary fundamental matrix of size
`n`: a unital C*-algebra `A ≠ 0` with a unitary `u ∈ M_n(A)` whose transpose is invertible, whose
entries generate a dense `*`-subalgebra, and with a `*`-homomorphism `Δ : A → A ⊗ A` into the
minimal tensor product with `Δ u_ij = ∑ k, u_ik ⊗ u_kj`.

See more: bdv-ergodic-coactions-with p.20
See more: Maes, Van Daele, Notes on Compact Quantum Groups, arXiv:math/9803122, Proposition 3.8; §7
(after Woronowicz, 1991)
Convention: Woronowicz's general definition with u unitary, as for SU_q(2) and A_o(F): invertibility of the transpose stands in place of counit and antipode, which need not be bounded; Banica's Woronowicz algebras (bounded ε, S(u_ij) = u_ji*) are its special case of Kac type. -/
structure CompactMatrixQuantumGroup (n : ℕ) where
  /-- The C*-algebra of continuous functions on the quantum group. -/
  carrier : Type u
  [cstarAlgebra : CStarAlgebra carrier]
  [nontrivial : Nontrivial carrier]
  /-- The fundamental matrix. -/
  fund : Matrix (Fin n) (Fin n) carrier
  /-- The fundamental matrix is unitary. -/
  fund_mem_unitary : fund ∈ unitary (Matrix (Fin n) (Fin n) carrier)
  /-- The transposed matrix is invertible. -/
  isUnit_transpose : IsUnit fund.transpose
  /-- The entries generate a dense `*`-subalgebra. -/
  dense_adjoin : Dense (StarAlgebra.adjoin ℂ (Set.range fun p : Fin n × Fin n => fund p.1 p.2) :
    Set carrier)
  /-- The comultiplication. -/
  comul : carrier →⋆ₐ[ℂ] CStarMinTensor carrier carrier
  /-- Its values on the entries of the fundamental matrix. -/
  comul_fund : ∀ i j, comul (fund i j) = ∑ k, CStarMinTensor.tmul (fund i k) (fund k j)

namespace CompactMatrixQuantumGroup

variable {n : ℕ} (G : CompactMatrixQuantumGroup n)

noncomputable instance : CStarAlgebra G.carrier := G.cstarAlgebra
instance : Nontrivial G.carrier := G.nontrivial

end CompactMatrixQuantumGroup
