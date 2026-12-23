/-
Relabelling of the indices of a quantum seed.
-/
import Canon.Cluster.QuantumSeed

/-!
# Relabelling of quantum seeds

The indices of a quantum seed `(B, Λ, M)` may be permuted, as long as the exchangeable ones stay
exchangeable: the rows and columns of the two matrices and the standard basis of the lattice on
which the toric frame `M` lives are permuted together. Quantum seeds are often considered up to this
operation.

* `Published.Cluster.relabelQuantumSeed σ hσ S` is the quantum seed `S` with the index `i` renamed
  to `σ i`.
-/

namespace Published.Cluster

open Matrix _root_.Cluster

variable {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ex : Finset ι}

/-- The *relabelling* of a quantum seed `(B, Λ, M)` by a permutation `σ` of its indices that maps
the exchangeable indices to exchangeable ones: the index `i` is renamed to `σ i` in the rows and the
columns of the matrices `B` and `Λ` and in the standard basis of the lattice, so that the new
variable at `σ i` is the old variable at `i`.

See more: berenstein-zelevinsky-quantum-cluster p.11
See more: muller-skein-cluster-marked-surfaces p.29
Convention: the set of exchangeable indices is fixed, so the permutation preserves it. -/
def relabelQuantumSeed (σ : Equiv.Perm ι) (hσ : ∀ i, σ i ∈ ex ↔ i ∈ ex)
    (S : QuantumSeed v F ex) : QuantumSeed v F ex where
  B := S.B.submatrix σ.symm fun j => ⟨σ.symm j, (hσ _).1 (by simp)⟩
  Λ := S.Λ.submatrix σ.symm σ.symm
  M α := S.M (α ∘ σ)
  principal_skew i j :=
    S.principal_skew ⟨σ.symm i, (hσ _).1 (by simp)⟩ ⟨σ.symm j, (hσ _).1 (by simp)⟩
  Λ_skew _ _ := S.Λ_skew _ _
  compatible := by
    obtain ⟨D, hD, h⟩ := S.compatible
    refine ⟨D ∘ σ.symm, fun i => hD _, ?_⟩
    rw [submatrix_mul_equiv, h]
    ext i j
    simp [diagonal_mul]
  M_mul α β := by
    rw [S.M_mul, submatrix_mulVec_equiv, dotProduct_comp_equiv_symm]
    rfl
  M_linearIndependent := S.M_linearIndependent.comp _ σ.surjective.injective_comp_right
  M_fractions x := by
    have h : Set.range (fun α : ι → ℤ => S.M (α ∘ σ)) = Set.range S.M :=
      σ.injective.surjective_comp_right.range_comp S.M
    rw [h]
    exact S.M_fractions x

end Published.Cluster
